import FourierNormalForm
import AxisRotation

open Matrix
open scoped Quaternion ComplexConjugate BigOperators Matrix

namespace QuaternionMUB

lemma modulusSq_smul (x : ℝ) (q : H) : modulusSq (x • q) = x^2 * modulusSq q := by
  calc
    modulusSq (x • q) = Quaternion.normSq (x • q) := (Quaternion.normSq_def' _).symm
    _ = x^2 * Quaternion.normSq q := Quaternion.normSq_smul x q
    _ = x^2 * modulusSq q := congrArg (x^2 * ·) (Quaternion.normSq_def' q)

lemma real_conjTranspose_smul (x : ℝ) (M : ThreeMatrix) :
    (x • M)ᴴ = x • Mᴴ := by
  apply Matrix.ext
  intro i j
  exact Quaternion.star_smul x (M j i)

lemma rawFourier_star (i j : Fin 3) :
    star (rawFourier i j) = fromParts (conj (wave (i * j))) 0 := by
  apply QuaternionAlgebra.ext <;> simp [rawFourier, fromParts]

theorem full_family_gives_phase_triples (hf : CompleteFamily 3) :
    ∃ p : Fin 6 → Fin 3 → H,
      (∀ b r, modulusSq (p b r) = 1) ∧
      ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r) := by
  obtain ⟨B, _, hB, hCross⟩ := hf
  let U (b : Fin 7) : ThreeMatrix := Matrix.of fun i j => B b j i
  have hU (b : Fin 7) : (U b)ᴴ * U b = 1 := by
    apply Matrix.ext
    intro i j
    simpa [U, inner, Matrix.mul_apply, Matrix.one_apply] using hB b i j
  have hU' : U 0 * (U 0)ᴴ = 1 := mul_eq_one_comm.mp (hU 0)
  let V (b : Fin 6) : ThreeMatrix := (U 0)ᴴ * U b.succ
  let M (b : Fin 6) : ThreeMatrix := (Real.sqrt 3) • V b
  have hV (b c : Fin 6) : (V b)ᴴ * V c = (U b.succ)ᴴ * U c.succ := by
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc]
    rw [mul_assoc ((U b.succ)ᴴ), hU', mul_one]
  have hr : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hM (b : Fin 6) : (M b)ᴴ * M b = (3 : ℝ) • (1 : ThreeMatrix) := by
    simp only [M, real_conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two, hr, hV, hU]
  have hMu (b : Fin 6) (i j : Fin 3) : modulusSq (M b i j) = 1 := by
    have hn : (0 : Fin 7) ≠ b.succ := (Fin.succ_ne_zero _).symm
    have hv : modulusSq (V b i j) = 1/3 := by
      simpa [V, U, inner, Matrix.mul_apply] using hCross 0 b.succ hn i j
    rw [show M b i j = (Real.sqrt 3) • V b i j from rfl, modulusSq_smul, hr, hv]
    norm_num
  have hpair (b c : Fin 6) (hbc : b ≠ c) (i j : Fin 3) :
      modulusSq (((M b)ᴴ * M c) i j) = 3 := by
    have hh : ((M b)ᴴ * M c) = (3 : ℝ) • ((U b.succ)ᴴ * U c.succ) := by
      simp only [M, real_conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← pow_two, hr, hV]
    rw [hh, Matrix.smul_apply, modulusSq_smul]
    have hv : modulusSq (((U b.succ)ᴴ * U c.succ) i j) = 1/3 := by
      simpa [U, inner, Matrix.mul_apply] using
        hCross b.succ c.succ (fun e => hbc (Fin.succ_inj.mp e)) i j
    rw [hv]
    norm_num
  choose p c hp hc hfactor using fun b => fourier_normal_form (M b) (hMu b) (hM b)
  refine ⟨p, hp, ?_⟩
  intro b a hba
  refine ⟨3, ?_⟩
  intro i j
  have hterm : (((M b)ᴴ * M a) i j) =
      star (c b i) * quaternionOverlap (fun r => star (p b r) * p a r) i j * c a j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hfactor, star_mul,
      quaternionOverlap, Finset.mul_sum, Finset.sum_mul, rawFourier_star]
    apply Finset.sum_congr rfl
    intro r _
    simp only [mul_assoc, rawFourier]
  have hz := hpair b a hba i j
  rw [hterm, modulusSq_mul, modulusSq_mul, modulusSq_star, hc, hc, one_mul, mul_one] at hz
  exact hz


end QuaternionMUB
