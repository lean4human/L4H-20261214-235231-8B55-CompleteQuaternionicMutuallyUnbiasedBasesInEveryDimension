import AxisAgreement

open Matrix
open scoped Quaternion BigOperators Matrix

namespace QuaternionMUB

abbrev ThreeMatrix := Matrix (Fin 3) (Fin 3) H

lemma modulusSq_mul (a b : H) : modulusSq (a * b) = modulusSq a * modulusSq b := by
  simpa only [Quaternion.normSq_def', modulusSq] using Quaternion.normSq.map_mul a b

lemma modulusSq_star (a : H) : modulusSq (star a) = modulusSq a := by
  simpa only [Quaternion.normSq_def', modulusSq] using Quaternion.normSq_star a

lemma diagonal_unit (a : Fin 3 → H) (ha : ∀ i, modulusSq (a i) = 1) :
    (diagonal a)ᴴ * diagonal a = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [Matrix.diagonal_conjTranspose, star_mul_unit _ (ha i)]
  · simp [Matrix.diagonal_conjTranspose, h]

theorem dephase_unit_matrix (M : ThreeMatrix) (hu : ∀ i j, modulusSq (M i j) = 1)
    (hM : Mᴴ * M = (3 : ℝ) • (1 : ThreeMatrix)) :
    ∃ (L R : Fin 3 → H) (a : H), (∀ i, modulusSq (L i) = 1) ∧
      (∀ i, modulusSq (R i) = 1) ∧ a.re = (-1 : ℝ) / 2 ∧ modulusSq a = 1 ∧
      diagonal L * M * diagonal R = !![1, 1, 1; 1, a, star a; 1, star a, a] := by
  classical
  let L (i : Fin 3) := star (M i 0)
  let R (j : Fin 3) := star (L 0 * M 0 j)
  let N := diagonal L * M * diagonal R
  have hL (i) : modulusSq (L i) = 1 := by simp [L, modulusSq_star, hu]
  have hR (j) : modulusSq (R j) = 1 := by simp [R, modulusSq_star, modulusSq_mul, hL, hu]
  have nentry (i j) : N i j = L i * M i j * R j := by
    simp [N, diagonal_mul, mul_diagonal]
  have hr (j) : N 0 j = 1 := by
    rw [nentry]
    exact mul_star_unit _ (by simp [modulusSq_mul, hL, hu])
  have hc (i) : N i 0 = 1 := by
    rw [nentry, show L i * M i 0 = 1 from star_mul_unit _ (hu i 0), one_mul]
    simp [R, L, star_mul_unit _ (hu 0 0)]
  have hNu (i j) : modulusSq (N i j) = 1 := by simp [nentry, modulusSq_mul, hL, hR, hu]
  have hN : Nᴴ * N = (3 : ℝ) • (1 : ThreeMatrix) := by
    dsimp [N]
    simp only [conjTranspose_mul, mul_assoc]
    rw [← mul_assoc (diagonal L)ᴴ, diagonal_unit L hL, one_mul]
    rw [← mul_assoc Mᴴ, hM, smul_mul_assoc, one_mul, mul_smul_comm, diagonal_unit R hR]
  have hinv : ((1 / 3 : ℝ) • Nᴴ) * N = 1 := by
    rw [smul_mul_assoc, hN, smul_smul]
    norm_num
  have hN' : N * ((1 / 3 : ℝ) • Nᴴ) = 1 := mul_eq_one_comm.mp hinv
  have hsc (j : Fin 3) (hj : j ≠ 0) : (∑ i, N i j) = 0 := by
    have he := congrArg (fun B : ThreeMatrix => B 0 j) hN
    simpa [mul_apply, Matrix.one_apply, ne_comm, hj, hc] using he
  have hsr (i : Fin 3) (hi : i ≠ 0) : (∑ j, N i j) = 0 := by
    have he := congrArg (fun B : ThreeMatrix => B i 0) hN'
    rw [mul_smul_comm] at he
    have hf : (1 / 3 : ℝ) • (∑ j, N i j) = 0 := by
      simpa [mul_apply, Matrix.one_apply, hi, hr] using he
    exact (smul_eq_zero.mp hf).resolve_left (by norm_num)
  obtain ⟨ha, hh⟩ := dephased_determined N hr hc hNu hsr hsc
  exact ⟨L, R, N 1 1, hL, hR, ha, hNu 1 1, hh⟩


end QuaternionMUB
