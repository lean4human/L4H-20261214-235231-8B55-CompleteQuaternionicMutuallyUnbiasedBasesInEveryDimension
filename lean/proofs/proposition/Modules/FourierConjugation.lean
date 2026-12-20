import UnitaryDephase

open Matrix
open scoped Quaternion ComplexConjugate BigOperators Matrix

namespace QuaternionMUB

noncomputable def fourierRoot : H := fromParts root 0

lemma fourierRoot_unit : modulusSq fourierRoot = 1 := by
  rw [fourierRoot, modulus_parts]
  have h := root_conj_mul
  have h' := congrArg Complex.re h
  simpa [Complex.mul_re, Complex.normSq_apply, pow_two] using h'

lemma cube_root_relation (a : H) (ha : a.re = (-1 : ℝ) / 2) (hu : modulusSq a = 1) :
    a * a + a = -1 := by
  have hbar : star a = -1 - a := by
    apply QuaternionAlgebra.ext <;> simp [ha] <;> norm_num
  have hp := mul_star_unit a hu
  rw [hbar, mul_sub, mul_neg, mul_one] at hp
  calc
    a * a + a = -(-a - a * a) := by abel
    _ = -1 := congrArg Neg.neg hp

lemma scale_unit (v : H) (hv : v ≠ 0) :
    modulusSq ((Real.sqrt (modulusSq v))⁻¹ • v) = 1 := by
  have hn : modulusSq v ≠ 0 := fun h => hv <| Quaternion.normSq_eq_zero.mp
    (by simpa only [Quaternion.normSq_def', modulusSq] using h)
  have hp : 0 ≤ modulusSq v := by unfold modulusSq; positivity
  have hs := Real.sq_sqrt hp
  have he : Quaternion.normSq v = modulusSq v := Quaternion.normSq_def' v
  calc
    modulusSq ((Real.sqrt (modulusSq v))⁻¹ • v) =
      Quaternion.normSq ((Real.sqrt (modulusSq v))⁻¹ • v) := (Quaternion.normSq_def' _).symm
    _ = 1 := by rw [Quaternion.normSq_smul, he, inv_pow, hs, inv_mul_cancel₀ hn]

theorem conjugate_fourier_root (a : H) (ha : a.re = (-1 : ℝ) / 2)
    (hu : modulusSq a = 1) :
    ∃ q : H, modulusSq q = 1 ∧ a = q * fourierRoot * star q := by
  let b := fourierRoot
  let v := a + b + 1
  have hb : b.re = (-1 : ℝ) / 2 := rfl
  have ha' := cube_root_relation a ha hu
  have hb' := cube_root_relation b hb fourierRoot_unit
  by_cases hv : v = 0
  · have h : a = star b := by
      have h' : a = -1 - b := eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hv)
      rw [h']
      apply QuaternionAlgebra.ext <;> norm_num [hb]
    refine ⟨qJ, by norm_num [qJ, modulusSq], ?_⟩
    rw [h]
    change star b = qJ * b * star qJ
    apply QuaternionAlgebra.ext <;>
      simp [b, qJ, fourierRoot, fromParts]
  · have hab : a * v = v * b := by
      calc
        a * v = a * a + a + a * b := by dsimp [v]; noncomm_ring
        _ = a * b + (b * b + b) := by rw [ha', hb']; abel
        _ = v * b := by dsimp [v]; noncomm_ring
    let q := (Real.sqrt (modulusSq v))⁻¹ • v
    have hqu : modulusSq q = 1 := scale_unit v hv
    have hq : a * q = q * b := by
      dsimp [q]
      rw [mul_smul_comm, smul_mul_assoc, hab]
    exact ⟨q, hqu, by rw [← hq, mul_assoc, mul_star_unit q hqu, mul_one]⟩


end QuaternionMUB
