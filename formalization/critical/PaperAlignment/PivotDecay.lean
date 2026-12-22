import Critical.MeterTrial

/-! Restore the paper parameter L = -log ε and the parameter q = g².
The full factor g n^(-1/50) is kept at every boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Pivot
open Tangent Trajectory Trajectory.Body
set_option maxHeartbeats 480000
variable {C N : ℝ} (a : Pivot C N) (ρ : Body)

def forward : Body :=
  (a.shift + ρ.1 / a.p.s 0 ^ 2, a.slope + a.p.g * ρ.2.1, ρ.2.2)

theorem signs :
    a.forward ρ = (-(a.move ρ).1, -2*a.p.g*(a.move ρ).2.1,-(a.move ρ).2.2) := by
  have hp := a.p.coupling
  simp only [move,forward,neg_neg]
  congr 2
  field_simp
  ring

theorem scalar_adjust (he : a.hit ρ) :
    |(a.forward ρ).1| * a.p.s 0 ^ 2 ≤ |a.shift| * a.p.s 0 ^ 2 +
      184*(1+C)*a.p.g^2*N^(-1/200:ℝ) := by
  let b := a.p.budget a.ready
  have h := (a.chain ρ).all_coordinates (a.end_at ρ he)
  have hc := a.ready.constant
  have hg := a.p.coupling
  have h₁ := (Budget.attenuate (p := b) a.ready.large a.p.small).1
  have hu := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 184*(1+C)*a.p.g^2)
  have ht : |ρ.1| ≤ 184*(1+C)*a.p.g^2*N^(-1/200:ℝ) := by
    change expense ρ.1 ρ.2.1 ‖ρ.2.2‖ ≤ 184*(1+C)*b.A*a.p.g*(a.p.g*N^(-1/50:ℝ)) at h
    unfold expense at h
    linarith only [h,hu,abs_nonneg ρ.2.1,abs_nonneg ‖ρ.2.2‖]
  have hs := sq_pos_of_pos (a.p.radius 0 (Nat.zero_le _))
  refine (mul_le_mul_of_nonneg_right (abs_add_le a.shift (ρ.1/a.p.s 0^2)) hs.le).trans ?_
  rw [add_mul,abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
  exact add_le_add le_rfl ht

theorem decay (he : a.hit ρ) (i : ℕ) (hi : i ≤ a.p.J) :
    (a.series ρ).D i ≤ 4*(1+C)*(a.p.g*N^(-1/50:ℝ))*
      (a.p.s 0/a.p.s i)^(1/4:ℝ) :=
  (a.chain ρ).decay (a.end_at ρ he) i hi

theorem T_decay :
    ∃! ρ : Body, a.hit ρ ∧
      (a.series ρ).m a.p.J = 0 ∧ (a.series ρ).z a.p.J = 0 ∧ (a.series ρ).v a.p.J = 0 ∧
      |(a.forward ρ).2.1 + a.d*(a.p.g^2)^2| ≤
        Tangent.cost C*(a.p.g^2)^2*N^(-1/200:ℝ) ∧
      ‖(a.forward ρ).2.2‖ ≤ 184*(1+C)*a.p.g^2*N^(-1/200:ℝ) ∧
      |(a.forward ρ).1| * a.p.s 0 ^ 2 ≤ |a.shift| * a.p.s 0 ^ 2 +
        184*(1+C)*a.p.g^2*N^(-1/200:ℝ) ∧
      ∀ i ≤ a.p.J, (a.series ρ).D i ≤ 4*(1+C)*(a.p.g*N^(-1/50:ℝ))*
        (a.p.s 0/a.p.s i)^(1/4:ℝ) := by
  obtain ⟨x,hx,hu⟩ := a.solve
  have h := a.end_at x hx
  obtain ⟨hv,hm,_⟩ := (a.chain x).velocity h a.ready.large a.p.small a.drift
  rw [abs_norm] at hm
  exact ⟨x,⟨hx,h.m,h.z,h.v,hv,hm,a.scalar_adjust x hx,a.decay x hx⟩,
    fun y hy => hu y hy.1⟩

end Critical.Shield.Method.Vary.Pivot
