import PlanarNormal

open scoped Quaternion

namespace QuaternionMUB

def TorusFamily : Prop :=
  ∃ a u c v : Fin 6 → Fin 3 → ℝ,
    (∀ b r, (a b r)^2+(u b r)^2=1 ∧ (c b r)^2+(v b r)^2=1) ∧
    ∀ b d, b≠d → Flat (fun r =>
      star (jPlane (a b r) (u b r) * iPlane (c b r) (v b r)) *
        (jPlane (a d r) (u d r) * iPlane (c d r) (v d r)))

theorem phase_family_iff_two_plane_factors : PhaseFamily ↔ TorusFamily := by
  classical
  constructor
  · rintro ⟨p,hu,hf⟩
    obtain ⟨q,hq,hp⟩ := phase_family_planar_normal_form p hu hf
    choose a u c v ha hv he using hp
    refine ⟨a,u,c,v,fun b r => ⟨ha b r,hv b r⟩,fun b d hbd => ?_⟩
    convert hf b d hbd using 1
    funext r
    rw [he b r,he d r]
    simp only [star_mul,mul_assoc]
    rw [← mul_assoc (star (q r)) (q r),star_mul_unit _ (hq r),one_mul]
  · rintro ⟨a,u,c,v,hu,hf⟩
    refine ⟨fun b r => jPlane (a b r) (u b r) * iPlane (c b r) (v b r),?_ ,hf⟩
    intro b r
    rw [modulusSq_mul]
    have ha : modulusSq (jPlane (a b r) (u b r))=1 := by
      simpa [jPlane,modulusSq] using (hu b r).1
    have hc : modulusSq (iPlane (c b r) (v b r))=1 := by
      simpa [iPlane,modulusSq] using (hu b r).2
    rw [ha,hc,mul_one]

theorem full_family_iff_two_plane_factors : CompleteFamily 3 ↔ TorusFamily :=
  full_family_iff_phase_triples.trans phase_family_iff_two_plane_factors


end QuaternionMUB
