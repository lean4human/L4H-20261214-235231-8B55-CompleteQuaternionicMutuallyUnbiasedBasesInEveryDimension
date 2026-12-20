import TorusCorrelations

open scoped ComplexConjugate

namespace QuaternionMUB

def triangleDiscriminant (a b c : ℝ) : ℝ :=
  2*(a*b+b*c+c*a)-(a^2+b^2+c^2)

theorem triangle_discriminant_of_zero_sum (u v w : ℂ) (h : u+v+w=0) :
    triangleDiscriminant (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) =
      4*(u.re*v.im-u.im*v.re)^2 := by
  have hw : w= -(u+v) := eq_neg_of_add_eq_zero_right h
  rw [hw]
  simp [triangleDiscriminant,Complex.normSq_apply]
  ring

theorem zero_correlation_magnitude_constraint (x y z : ℂ) (h : correlation x y z=0) :
    0 ≤ triangleDiscriminant
      (Complex.normSq x*Complex.normSq y)
      (Complex.normSq y*Complex.normSq z)
      (Complex.normSq z*Complex.normSq x) := by
  have he := triangle_discriminant_of_zero_sum (x*conj y) (y*conj z) (z*conj x) h
  simp only [Complex.normSq_mul,Complex.normSq_conj] at he
  rw [he]
  positivity

theorem torus_pair_magnitude_constraints (a u c v : Fin 6 → Fin 3 → ℝ) (b d : Fin 6)
    (hu : ∀ b r, (c b r)^2+(v b r)^2=1)
    (h : let phase (k : Fin 6) (r : Fin 3) : ℂ := ⟨c k r,v k r⟩
         let x (r : Fin 3) := (a b r*a d r+u b r*u d r) •
           (conj (phase b r)*phase d r)
         let y (r : Fin 3) := (a b r*u d r-u b r*a d r) •
           (conj (phase b r)*conj (phase d r))
         correlation (x 0) (x 1) (x 2)=0 ∧ correlation (y 0) (y 1) (y 2)=0) :
    let A (r : Fin 3) := (a b r*a d r+u b r*u d r)^2
    let B (r : Fin 3) := (a b r*u d r-u b r*a d r)^2
    0 ≤ triangleDiscriminant (A 0*A 1) (A 1*A 2) (A 2*A 0) ∧
    0 ≤ triangleDiscriminant (B 0*B 1) (B 1*B 2) (B 2*B 0) := by
  let phase (k : Fin 6) (r : Fin 3) : ℂ := ⟨c k r,v k r⟩
  let x (r : Fin 3) := (a b r*a d r+u b r*u d r) •
    (conj (phase b r)*phase d r)
  let y (r : Fin 3) := (a b r*u d r-u b r*a d r) •
    (conj (phase b r)*conj (phase d r))
  have hp (k : Fin 6) (r : Fin 3) : Complex.normSq (phase k r)=1 := by
    simpa [phase,Complex.normSq_apply,pow_two] using hu k r
  have hs (t : ℝ) (z : ℂ) : Complex.normSq (t • z)=t^2*Complex.normSq z := by
    simp [Complex.normSq_apply]
    ring
  have hx (r : Fin 3) : Complex.normSq (x r)=(a b r*a d r+u b r*u d r)^2 := by
    simp only [x,hs,Complex.normSq_mul,Complex.normSq_conj,hp,mul_one]
  have hy (r : Fin 3) : Complex.normSq (y r)=(a b r*u d r-u b r*a d r)^2 := by
    simp only [y,hs,Complex.normSq_mul,Complex.normSq_conj,hp,mul_one]
  constructor
  · simpa only [hx] using (zero_correlation_magnitude_constraint (x 0) (x 1) (x 2) h.1)
  · simpa only [hy] using (zero_correlation_magnitude_constraint (y 0) (y 1) (y 2) h.2)


end QuaternionMUB
