import FourierNormalization
import AxisRanks

open Matrix
open scoped Quaternion ComplexConjugate BigOperators Matrix

namespace QuaternionMUB

abbrev PhaseFamily : Prop :=
  ∃ p : Fin 6 → Fin 3 → H, (∀ b r, modulusSq (p b r) = 1) ∧
    ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r)

theorem phase_triples_give_full_family (hp : PhaseFamily) : CompleteFamily 3 := by
  obtain ⟨p, hu, hf⟩ := hp
  let F : ThreeMatrix := Matrix.of rawFourier
  let R (b : Fin 6) : ThreeMatrix := diagonal (p b) * F
  let V (b : Fin 6) : ThreeMatrix := (Real.sqrt 3)⁻¹ • R b
  let U : Fin 7 → ThreeMatrix := Fin.cases 1 V
  let B (b : Fin 7) (j i : Fin 3) : H := U b i j
  have hscale : ((Real.sqrt 3)⁻¹)^2 = (1 / 3 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have hR (b : Fin 6) : (R b)ᴴ * R b = (3 : ℝ) • (1 : ThreeMatrix) := by
    dsimp [R]
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (diagonal (p b))ᴴ,
      diagonal_unit _ (hu b), one_mul, rawFourier_ortho]
  have hV (b : Fin 6) : (V b)ᴴ * V b = 1 := by
    simp only [V, real_conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR]
    rw [← mul_assoc, ← pow_two, hscale]
    norm_num
  have hUV (b : Fin 7) : (U b)ᴴ * U b = 1 := by
    refine Fin.cases ?_ (fun a => ?_) b
    · simp [U]
    · exact hV a
  have hB (b : Fin 7) (i j : Fin 3) :
      inner (B b i) (B b j) = if i = j then 1 else 0 := by
    simpa [B, inner, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : ThreeMatrix => M i j) (hUV b)
  have hentry (b : Fin 6) (i j : Fin 3) : R b i j = p b i * rawFourier i j := by
    simp [R, F, Matrix.diagonal_mul]
  have hn (b : Fin 6) (i j : Fin 3) : modulusSq (V b i j) = 1/3 := by
    rw [show V b i j = (Real.sqrt 3)⁻¹ • R b i j from rfl,
      modulusSq_smul, hscale, hentry, modulusSq_mul, hu, rawFourier_modulus, mul_one, mul_one]
  have hVV (b c : Fin 6) (hbc : b ≠ c) (i j : Fin 3) :
      modulusSq (((V b)ᴴ * V c) i j) = 1/3 := by
    have hs : (V b)ᴴ * V c = (1 / 3 : ℝ) • ((R b)ᴴ * R c) := by
      simp only [V, real_conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← pow_two, hscale]
    have hR' : (((R b)ᴴ * R c) i j) =
        quaternionOverlap (fun r => star (p b r) * p c r) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentry, star_mul,
        quaternionOverlap, rawFourier_star]
      apply Finset.sum_congr rfl
      intro r _
      simp only [mul_assoc, rawFourier]
    rw [hs, Matrix.smul_apply, modulusSq_smul, hR']
    have hq (r : Fin 3) : modulusSq (star (p b r) * p c r) = 1 := by
      simp [modulusSq_mul, modulusSq_star, hu]
    rw [unit_flat_value _ hq (hf b c hbc)]
    norm_num
  have hCross (b c : Fin 7) (hbc : b ≠ c) (i j : Fin 3) :
      modulusSq (inner (B b i) (B c j)) = 1/3 := by
    change modulusSq (((U b)ᴴ * U c) i j) = 1/3
    revert hbc
    refine Fin.cases ?_ (fun a => ?_) b
    · refine Fin.cases (fun h => (h rfl).elim) (fun c _ => ?_) c
      simpa [U] using hn c i j
    · refine Fin.cases (fun _ => ?_) (fun c h => ?_) c
      · simpa [U, modulusSq_star] using hn a j i
      · exact hVV a c (fun e => h (congrArg Fin.succ e)) i j
  refine ⟨B, ?_, hB, hCross⟩
  intro b c he
  by_contra hne
  have hx := hCross b c hne 0 0
  rw [← he, hB] at hx
  norm_num [modulusSq] at hx

theorem full_family_iff_phase_triples : CompleteFamily 3 ↔ PhaseFamily :=
  ⟨full_family_gives_phase_triples, phase_triples_give_full_family⟩

theorem phase_family_is_planar (hp : PhaseFamily) :
    ∃ p : Fin 6 → Fin 3 → H, (∀ b r, modulusSq (p b r) = 1) ∧
      (∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r)) ∧
      ∀ r, ∃ n : H, n ≠ 0 ∧ n.re = 0 ∧ ∀ b, (star (axis (p b r)) * n).re = 0 := by
  obtain ⟨p, hu, hf⟩ := hp
  exact ⟨p, hu, hf, common_axis_normal p hu hf⟩


end QuaternionMUB
