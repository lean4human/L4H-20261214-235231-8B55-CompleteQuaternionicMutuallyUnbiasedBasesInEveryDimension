import CoordinateReduction

open Matrix
open scoped Quaternion ComplexConjugate BigOperators Matrix

namespace QuaternionMUB

lemma wave_norm (r : Fin 3) : Complex.normSq (wave r) = 1 := by
  fin_cases r <;> simp [wave, Complex.normSq_conj, norm_root]

lemma rawFourier_modulus (i j : Fin 3) : modulusSq (rawFourier i j) = 1 := by
  simp [rawFourier, modulus_parts, wave_norm]

lemma unit_flat_value (q : Fin 3 → H) (hq : ∀ r, modulusSq (q r) = 1)
    (hf : Flat q) (i j : Fin 3) : modulusSq (quaternionOverlap q i j) = 3 := by
  obtain ⟨hx, hy⟩ := (flat_iff_correlation q).mp hf
  obtain ⟨k, hk⟩ := hf
  rw [hk, ← hk 0 0]
  have hq' : (fun r => fromParts (complexPart (q r)) (perpendicularPart (q r))) = q := by
    funext r
    exact parts_reconstruct (q r)
  have he (r : Fin 3) : Complex.normSq (complexPart (q r)) +
      Complex.normSq (perpendicularPart (q r)) = 1 := by
    rw [← modulus_parts, parts_reconstruct, hq]
  have h0 (z : Fin 3 → ℂ) : spectrum z 0 = z 0 + z 1 + z 2 := by
    simp [spectrum, Fin.sum_univ_three, wave]
  have hh := congrArg (fun p : Fin 3 → H => modulusSq (quaternionOverlap p 0 0)) hq'
  rw [← hh, overlap_parts]
  simp only [sub_zero, neg_zero, modulus_parts, h0, spectrum_norm, hx, hy, Complex.zero_re]
  linarith only [he 0, he 1, he 2]

lemma rawFourier_ortho : (Matrix.of rawFourier)ᴴ * Matrix.of rawFourier =
    (3 : ℝ) • (1 : ThreeMatrix) := by
  apply Matrix.ext
  intro i j
  have hn : (root + conj root : ℂ) = -1 := by
    apply Complex.ext <;> norm_num [root]
  have hp (r : Fin 3) : star (rawFourier r i) * rawFourier r j =
      fromParts (wave (r * (j - i))) 0 := by
    rw [rawFourier_star]
    change fromParts (conj (wave (r*i))) 0 * fromParts (wave (r*j)) 0 = _
    have w := sandwich_parts (conj (wave (r * i))) 1 (wave (r * j)) 0
    simpa only [show fromParts 1 0 = (1 : H) from rfl, mul_one, one_mul, mul_zero, zero_mul,
      wave_conj, wave_mul, (frequency_arithmetic r i j).1] using w
  rw [Matrix.mul_apply]
  change (∑ r, star (rawFourier r i) * rawFourier r j) = _
  simp only [hp, Fin.sum_univ_three, ← fromParts_add, add_zero]
  have hw (k : Fin 3) : wave (0 * k) + wave (1 * k) + wave (2 * k) =
      if k = 0 then 3 else 0 := by
    fin_cases k <;> norm_num [wave] <;> linear_combination hn
  rw [hw]
  by_cases h : i = j
  · subst j
    apply QuaternionAlgebra.ext <;> norm_num [fromParts]
  · have hj : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    apply QuaternionAlgebra.ext <;> simp [hj, h, fromParts]


end QuaternionMUB
