import Noncollinear

open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

abbrev Flat (q : Fin 3 → H) : Prop :=
  ∃ k : ℝ, ∀ s t, modulusSq (quaternionOverlap q s t) = k

lemma flat_iff_correlation (q : Fin 3 → H) : Flat q ↔
    correlation (complexPart (q 0)) (complexPart (q 1)) (complexPart (q 2)) = 0 ∧
    correlation (perpendicularPart (q 0)) (perpendicularPart (q 1))
      (perpendicularPart (q 2)) = 0 := by
  have he : (fun r => fromParts (complexPart (q r)) (perpendicularPart (q r))) = q := by
    funext r
    exact parts_reconstruct (q r)
  simpa only [he] using (flat_quaternion_fourier
    (fun r => complexPart (q r)) (fun r => perpendicularPart (q r)))

lemma correlation_rotation (z : Fin 3 → ℂ) (r : Fin 3) :
    correlation (z (0+r)) (z (1+r)) (z (2+r)) = correlation (z 0) (z 1) (z 2) := by
  fin_cases r
  · rfl
  · change correlation (z 1) (z 2) (z 0) = _
    unfold correlation
    ring
  · change correlation (z 2) (z 0) (z 1) = _
    unfold correlation
    ring

lemma flat_rotate (q : Fin 3 → H) (r : Fin 3) (h : Flat q) :
    Flat (fun t => q (t+r)) := by
  rw [flat_iff_correlation] at h ⊢
  rcases h with ⟨hx,hy⟩
  exact ⟨(correlation_rotation (complexPart ∘ q) r).trans hx,
    (correlation_rotation (perpendicularPart ∘ q) r).trans hy⟩

theorem every_axis_not_collinear (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → Flat (fun r => star (p b r) * p c r))
    (r : Fin 3) :
    ∃ b : Fin 6, axis (p b r) ≠ axis (p 0 r) ∧ axis (p b r) ≠ -axis (p 0 r) := by
  let phase : Fin 6 → Fin 3 → H := fun b t => p b (t+r)
  have hu (b : Fin 6) (t : Fin 3) : modulusSq (phase b t) = 1 := hunit b (t+r)
  have hf (b c : Fin 6) (hne : b≠c) : Flat (fun t => star (phase b t) * phase c t) := by
    change Flat (fun t => star (p b (t+r)) * p c (t+r))
    exact flat_rotate (fun t => star (p b t) * p c t) r (hflat b c hne)
  have h := first_axis_not_collinear phase hu hf
  dsimp only [phase] at h
  simpa only [zero_add] using h

end QuaternionMUB
