import FourierConjugation

open Matrix
open scoped Quaternion ComplexConjugate BigOperators Matrix

namespace QuaternionMUB

noncomputable def rawFourier (i j : Fin 3) : H := fromParts (wave (i * j)) 0

lemma conjugate_shape (a q : H) (hq : modulusSq q = 1)
    (ha : a = q * fourierRoot * star q) (i j : Fin 3) :
    (!![1, 1, 1; 1, a, star a; 1, star a, a] : ThreeMatrix) i j =
      q * rawFourier i j * star q := by
  have hbar : star a = q * star fourierRoot * star q := by
    simp [ha, mul_assoc]
  have hbarroot : star fourierRoot = fromParts (conj root) 0 := by
    apply QuaternionAlgebra.ext <;> simp [fourierRoot, fromParts]
  have hu := mul_star_unit q hq
  fin_cases i <;> fin_cases j
  all_goals
    first
    | change 1 = q * 1 * star q
      rw [mul_one, hu]
    | exact ha
    | change star a = q * fromParts (conj root) 0 * star q
      rw [← hbarroot]
      exact hbar

theorem fourier_normal_form (M : ThreeMatrix) (hu : ∀ i j, modulusSq (M i j) = 1)
    (hM : Mᴴ * M = (3 : ℝ) • (1 : ThreeMatrix)) :
    ∃ (p c : Fin 3 → H), (∀ i, modulusSq (p i) = 1) ∧
      (∀ j, modulusSq (c j) = 1) ∧ ∀ i j, M i j = p i * rawFourier i j * c j := by
  obtain ⟨L, R, a, hL, hR, har, hau, hN⟩ := dephase_unit_matrix M hu hM
  obtain ⟨q, hq, ha⟩ := conjugate_fourier_root a har hau
  refine ⟨fun i => star (L i) * q, fun j => star q * star (R j), ?_, ?_, ?_⟩
  · intro i
    simp [modulusSq_mul, modulusSq_star, hL, hq]
  · intro j
    simp [modulusSq_mul, modulusSq_star, hR, hq]
  · intro i j
    have hh : L i * M i j * R j = q * rawFourier i j * star q := by
      have he := congrArg (fun B : ThreeMatrix => B i j) hN
      rw [conjugate_shape a q hq ha] at he
      simpa [diagonal_mul, mul_diagonal] using he
    calc
      M i j = star (L i) * (L i * M i j * R j) * star (R j) := by
        rw [← mul_assoc (star (L i)), ← mul_assoc (star (L i)),
          star_mul_unit _ (hL i), one_mul, mul_assoc (M i j) (R j) (star (R j)),
          show R j * star (R j) = 1 from mul_star_unit _ (hR j), mul_one]
      _ = _ := by rw [hh]; simp only [mul_assoc]


end QuaternionMUB
