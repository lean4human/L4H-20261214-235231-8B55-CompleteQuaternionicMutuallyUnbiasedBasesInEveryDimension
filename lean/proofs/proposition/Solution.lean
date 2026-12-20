import Target
import PairScore

open scoped Quaternion BigOperators
open QuaternionMUB

theorem QuaternionMUB.no_complete_family_three : ¬ CompleteFamily 3 := by
  intro H
  obtain ⟨a,u,c,v,hu,hf⟩ := full_family_iff_two_plane_factors.mp H
  let p (k : Fin 6) (r : Fin 3) := jPlane (a k r) (u k r)*iPlane (c k r) (v k r)
  have hunit (b : Fin 6) (r : Fin 3) : modulusSq (p b r)=1 := by
    unfold p
    rw [modulusSq_mul]
    have ha : modulusSq (jPlane (a b r) (u b r))=1 := by
      simpa [jPlane,modulusSq] using (hu b r).1
    have hc : modulusSq (iPlane (c b r) (v b r))=1 := by
      simpa [iPlane,modulusSq] using (hu b r).2
    rw [ha,hc,mul_one]
  let x := phaseAxisOverlap p
  let score (b d : Fin 6) := x 0 b d*x 1 b d+x 1 b d*x 2 b d+x 2 b d*x 0 b d
  have hsum (d : Fin 6) (r : Fin 3) : (∑ b, x r b d*x (r+1) b d)=0 :=
    axes_cross_moment p r (axis (p d r)) (axis (p d (r+1))) hunit hf
      (axis_re_zero _ (hunit d r)) (axis_re_zero _ (hunit d (r+1)))
  have hzero (d : Fin 6) : (∑ b, score b d)=0 := by
    have h₀ : (∑ b, x 0 b d*x 1 b d)=0 := hsum d 0
    have h₁ : (∑ b, x 1 b d*x 2 b d)=0 := hsum d 1
    have h₂ : (∑ b, x 2 b d*x 0 b d)=0 := hsum d 2
    simp only [score,Finset.sum_add_distrib,h₀,h₁,h₂,add_zero]
  have hxdiag (d : Fin 6) (r : Fin 3) : x r d d=1 := axis_dot_self _ (hunit d r)
  have hbound (b d : Fin 6) :
      (if b=d then (7/2:ℝ) else 0)-1/2 ≤ score b d := by
    by_cases hd : b=d
    · subst b
      simp only [score,hxdiag,ite_true]
      norm_num
    · simpa [hd] using torus_pair_score_bound a u c v hu hf b d hd
  have hc := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hbound b 0)
  rw [hzero,Finset.sum_sub_distrib] at hc
  norm_num at hc

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact QuaternionMUB.no_complete_family_three (h 3 (by decide))
