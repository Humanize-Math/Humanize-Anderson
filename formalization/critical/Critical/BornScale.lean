import Critical.BornRates
import Critical.BornHistory
import Critical.RecordShift

/-! Initial scale inequalities for a point in the physical corridor.
All smallness conditions below hold uniformly in the chosen mesh. -/
noncomputable section
namespace Critical.Shield.Method.Charge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Outer Topology
open scoped FixedMass NNReal InnerProductSpace
set_option maxHeartbeats 260000
variable {β N K B L J D C R S A x g M δ : ℝ} {q : Plan β} {p : Record.Point N L}


theorem point_rates (p : Record.Point N L) :
    1 ≤ N*p.g^2 ∧ p.g^2 ≤ 64/N := by
  have hn : 0 < N := p.size.length ▸ p.i.length_pos
  have h₀ := pow_le_pow_left₀ zero_le_one p.coupling_scale 2
  rw [one_pow,mul_pow,Real.sq_sqrt hn.le] at h₀
  refine ⟨h₀,?_⟩
  have h₁ : p.g = p.i.strength / Real.sqrt N := by
    exact congrArg (fun t => p.i.strength / Real.sqrt t) p.size.length
  rw [h₁,div_pow,Real.sq_sqrt hn.le]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ p.i.coupling_pos.le
      (p.size.strength.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)) 2).trans_eq
        (by norm_num)) hn.le

theorem point_clear (φ : UnitTorusMollifier)
    (hn : 2*(φ.radius+3) ≤ N) (p : Record.Point N L) :
    p.i.ε * (2*(φ.radius+3)) < 1 := by
  have he : 2*(φ.radius+3) < Real.exp p.i.length := by
    rw [p.size.length]
    linarith only [hn,Real.add_one_le_exp N]
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at he
  exact he

theorem point_scale (p : Record.Point N L) (hu : p.i.ε^2 ≤ S) (hj : 0 ≤ J)
    (hm : |p.c-1| ≤ J*p.g^2/p.i.ε^2) :
    1 ≤ S^2/p.i.ε^4 ∧ S*|p.c-1| ≤ J * amplitudeSq p.i S p.g := by
  have hp := p.i.positive
  have ht := (sq_pos_of_pos hp).trans_le hu
  have hr : 1 ≤ S/p.i.ε^2 := (one_le_div (by positivity)).mpr hu
  have hs : (S/p.i.ε^2)^2 = S^2/p.i.ε^4 := by ring
  refine ⟨(one_le_pow₀ hr).trans_eq hs,?_⟩
  refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
  calc
    _ = J*p.g^2*(S/p.i.ε^2) := by ring
    _ ≤ J*p.g^2*(S/p.i.ε^2)^2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hr (by decide)) (by positivity)
    _ = _ := by unfold amplitudeSq; ring

end Critical.Shield.Method.Charge
