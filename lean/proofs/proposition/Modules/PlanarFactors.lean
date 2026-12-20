import PlanarEdges

open scoped Quaternion

namespace QuaternionMUB

private lemma axis_j_component (q : H) :
    (axis q).imJ = 2*(q.imI*q.imJ + q.re*q.imK) := by
  simp [axis,qI]
  ring

theorem factor_unit_quaternion_in_axis_plane (q : H)
    (hu : modulusSq q = 1) (hp : (axis q).imJ = 0) :
    ∃ a b c d : ℝ, a^2+b^2=1 ∧ c^2+d^2=1 ∧ q=jPlane a b*iPlane c d := by
  rcases q with ⟨x,y,z,w⟩
  have hq : x^2+y^2+z^2+w^2=1 := hu
  rw [axis_j_component] at hp
  change 2*(y*z+x*w)=0 at hp
  have hdet : y*z+x*w=0 := by linarith only [hp]
  let t := Real.sqrt (x^2+y^2)
  have ht : t^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  by_cases hzero : t=0
  · have hx : x=0 := by nlinarith only [ht,hzero,sq_nonneg y]
    have hy : y=0 := by nlinarith only [ht,hzero,sq_nonneg x]
    refine ⟨0,1,z,-w,by norm_num,?_,?_⟩
    · nlinarith only [hq,hx,hy]
    · apply QuaternionAlgebra.ext <;> simp [iPlane,jPlane,hx,hy]
  let c := x/t
  let d := y/t
  let v := (x*z-y*w)/t
  have hcd : c^2+d^2=1 := by
    dsimp [c,d]
    field_simp
    nlinarith only [ht]
  have hvc : v*c=z := by
    dsimp [v,c]
    field_simp
    nlinarith only [congrArg (fun a => y*a) hdet, congrArg (fun a => z*a) ht]
  have hvd : v*d= -w := by
    dsimp [v,d]
    field_simp
    nlinarith only [congrArg (fun a => x*a) hdet, congrArg (fun a => w*a) ht]
  have hv : z^2+w^2=v^2 := by
    calc
      z^2+w^2=(v*c)^2+(v*d)^2 := by rw [hvc,hvd,neg_sq]
      _=v^2*(c^2+d^2) := by ring
      _=v^2 := by rw [hcd,mul_one]
  have hx : t*c=x := by
    dsimp [c]
    field_simp
  have hy : t*d=y := by
    dsimp [d]
    field_simp
  refine ⟨t,v,c,d,by linarith only [ht,hv,hq],hcd,?_⟩
  apply QuaternionAlgebra.ext <;> simp [iPlane,jPlane,hx,hy,hvc,hvd]


end QuaternionMUB
