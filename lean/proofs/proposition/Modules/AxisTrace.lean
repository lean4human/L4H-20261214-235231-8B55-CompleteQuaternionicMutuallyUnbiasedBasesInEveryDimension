import EdgeBasis

open scoped Quaternion Matrix BigOperators
namespace QuaternionMUB

lemma re_conjugate (p z : H) (hp : modulusSq p = 1) :
    (p*z*star p).re = z.re := by
  rw [mul_re_rotate, star_mul_unit p hp, mul_one]

lemma re_conjugate_star (p z : H) (hp : modulusSq p = 1) :
    (star p*z*p).re = z.re := by
  rw [mul_re_rotate, mul_star_unit p hp, mul_one]

lemma imaginary_pair_trace (x y : H) (hx : x.re=0) (hy : y.re=0) :
    (x*y).re + ((-qI)*x*qI*y).re = -(2 * x.imI * y.imI) := by
  simp [qI, hx, hy]
  ring

lemma axis_pair_dot (p x : H) :
    (star (axis p) * x).re = (star p*x*p).imI := by
  have hi : star qI = -qI := by
    apply QuaternionAlgebra.ext <;> simp [qI]
  unfold axis
  rw [star_mul, star_mul, star_star, hi, mul_re_rotate]
  simp [qI] <;> ring

theorem edge_axis_trace (p r x y : H)
    (hp : modulusSq p = 1) (hr : modulusSq r = 1)
    (hx : x.re = 0) (hy : y.re = 0) :
    let e := p * star r
    let f := p * qI * star r
    (star e * (x*e*y)).re + (star f * (x*f*y)).re =
      -(2 * (star (axis p) * x).re * (star (axis r) * y).re) := by
  dsimp only
  have hi : star qI = -qI := by
    apply QuaternionAlgebra.ext <;> simp [qI]
  have h₁ :
    star (p*star r) * (x*(p*star r)*y) =
      r*((star p*x*p)*(star r*y*r))*star r := by
    rw [star_mul, star_star]
    simp only [mul_assoc, ← mul_assoc y r (star r), mul_star_unit r hr, mul_one]
  have h₂ :
    star (p*qI*star r) * (x*(p*qI*star r)*y) =
      r*((-qI*(star p*x*p)*qI)*(star r*y*r))*star r := by
    rw [star_mul, star_mul, star_star, hi]
    simp only [mul_assoc, ← mul_assoc y r (star r), mul_star_unit r hr, mul_one]
  rw [h₁, h₂, re_conjugate r _ hr, re_conjugate r _ hr, axis_pair_dot, axis_pair_dot]
  have hxr : (star p*x*p).re=0 := (re_conjugate_star p x hp).trans hx
  have hyr : (star r*y*r).re=0 := (re_conjugate_star r y hr).trans hy
  simpa only [mul_assoc] using imaginary_pair_trace (star p*x*p) (star r*y*r) hxr hyr

end QuaternionMUB
