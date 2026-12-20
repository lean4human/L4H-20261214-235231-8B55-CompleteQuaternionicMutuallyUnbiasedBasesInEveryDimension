import AxisSigns

open scoped Quaternion Matrix BigOperators
namespace QuaternionMUB

def orientedAxis {ι : Type*} (p : ι → Fin 3 → H) (flip : ι → Bool)
    (b : ι) (r : Fin 3) : H :=
  if flip b then -axis (p b r) else axis (p b r)

lemma signed_axis_agreement (p : Fin 6 → Fin 3 → H) (flip : Fin 6 → Bool)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k)
    (hzero : ∀ b c, orientedAxis p flip b 0 = orientedAxis p flip c 0) :
    (∀ b c, orientedAxis p flip b 1 = orientedAxis p flip c 1) ∨
    (∀ b c, orientedAxis p flip b 2 = orientedAxis p flip c 2) := by
  apply one_coordinate_constant
  intro b c hbc
  have h := hzero b c
  cases hb : flip b <;> cases hc : flip c <;> simp [orientedAxis,hb,hc] at h ⊢
  · exact pair_equal_axis _ _ (hunit b) (hunit c) (hflat b c hbc) h
  · exact pair_opposite_axis _ _ (hunit b) (hunit c) (hflat b c hbc) h
  · have h' : axis (p b 0) = -axis (p c 0) := by
      simpa only [neg_neg] using congrArg Neg.neg h
    rcases pair_opposite_axis _ _ (hunit b) (hunit c) (hflat b c hbc) h' with hl | hr
    · left
      simpa only [neg_neg] using congrArg Neg.neg hl
    · right
      simpa only [neg_neg] using congrArg Neg.neg hr
  · exact pair_equal_axis _ _ (hunit b) (hunit c) (hflat b c hbc) h

lemma signed_two_constant_axes_impossible (p : Fin 6 → Fin 3 → H) (flip : Fin 6 → Bool)
    (r : Fin 3)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k)
    (hx : ∀ b, orientedAxis p flip b r = orientedAxis p flip 0 r)
    (hy : ∀ b, orientedAxis p flip b (r+1) = orientedAxis p flip 0 (r+1)) : False := by
  let x := orientedAxis p flip 0 r
  let y := orientedAxis p flip 0 (r+1)
  have hreal (s : Fin 3) : (orientedAxis p flip 0 s).re=0 := by
    cases h : flip 0 <;> simp [orientedAxis, h, axis_re_zero _ (hunit 0 s)]
  have hself (s : Fin 3) :
      (star (orientedAxis p flip 0 s) * orientedAxis p flip 0 s).re=1 := by
    cases h : flip 0 <;> simp only [orientedAxis,h,Bool.false_eq_true,ite_false,
      ite_true,star_neg,neg_mul_neg,axis_dot_self _ (hunit 0 s)]
  have hzero := axes_cross_moment p r x y hunit hflat (hreal r) (hreal (r+1))
  have h (b : Fin 6) :
      (star (axis (p b r)) * x).re * (star (axis (p b (r+1))) * y).re = 1 := by
    have h₁ :
        (star (orientedAxis p flip b r) * x).re *
          (star (orientedAxis p flip b (r+1)) * y).re = 1 := by
      rw [hx b, hy b]
      exact (congrArg₂ (·*·) (hself r) (hself (r+1))).trans (one_mul _)
    cases hb : flip b <;> simpa only [orientedAxis, hb, Bool.false_eq_true,
      ite_false, ite_true, star_neg, neg_mul, QuaternionAlgebra.re_neg, mul_neg, neg_neg] using h₁
  simp_rw [h] at hzero
  norm_num at hzero

theorem first_axis_not_collinear (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k) :
    ∃ b : Fin 6, axis (p b 0) ≠ axis (p 0 0) ∧ axis (p b 0) ≠ -axis (p 0 0) := by
  classical
  by_contra! h
  let flip := fun b : Fin 6 => decide (axis (p b 0) ≠ axis (p 0 0))
  have hzero (b : Fin 6) : orientedAxis p flip b 0 = axis (p 0 0) := by
    by_cases he : axis (p b 0) = axis (p 0 0)
    · simp [orientedAxis,flip,he]
    · simp [orientedAxis,flip,h b he]
  rcases signed_axis_agreement p flip hunit hflat (fun b c => (hzero b).trans (hzero c).symm) with h₁ | h₂
  · exact signed_two_constant_axes_impossible p flip 0 hunit hflat
      (fun b => (hzero b).trans (hzero 0).symm) (fun b => h₁ b 0)
  · exact signed_two_constant_axes_impossible p flip 2 hunit hflat
      (fun b => h₂ b 0) (fun b => (hzero b).trans (hzero 0).symm)

end QuaternionMUB
