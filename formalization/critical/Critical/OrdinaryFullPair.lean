import Critical.ClockTreePowers
import Critical.OrdinaryThirdSource

/-! Restore the diagonal mass after the projected covariance estimate.
This keeps the constant at order N⁻¹ on the entire retained interval. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

namespace Ordinary
open Mean.PairPath OffBall.Source.Boot WickPrefix


theorem pair_size (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        fullCost μ₀ (r.field j t) t coarseCovarianceOrder ≤ C/N := by
  obtain ⟨A,hA,hp⟩ := projected_pair (scope:=scope) h hb d
  obtain ⟨U,hU,hu⟩ := restore_second
  obtain ⟨C,hC,hc⟩ := local_pair W φ m L J d.profiles d.moving hb
  obtain ⟨K,hK,hk⟩ := hc (truncated e) (min_le_right _ _)
  let H := C*(2*Real.pi)^2
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨2*A+U*H,by positivity,?_⟩
  filter_upwards [hp,hk,upto (scope:=scope) h hK,eventually_ge_atTop (1:ℝ)] with N hp hk he hn
  intro b ha hv r j hj t ht
  subst N
  have hi := hj.trans r.prior
  have hx := scan_arc hi (retained_arc r hj ht)
  have hc := hk b.p rfl hv.1 j (hi.trans b.inside.le) t hx
    (fun l hl => hv.2.1 l (hl.trans_le hi)) (he b rfl hv j hi t hx)
  have hg : 0 < coupling b.p.i.strength b.p.i.ε :=
    div_pos b.p.i.coupling_pos (Real.sqrt_pos.mpr b.p.i.length_pos)
  have hprice := pow_le_pow_left₀ hg.le (corridor_tiny hv.1.corridor) 2
  rw [mul_pow,← pow_mul,show (256*2:ℕ) = 512 from rfl,tiny_512 b.p.i.length_pos] at hprice
  rw [retained_field hv.1.origin r hj ht] at hc
  have hm : loadAt μ₀ (r.field j t) 2 t ≤ H/b.p.i.length :=
    hc.trans ((mul_le_mul_of_nonneg_left hprice hC.le).trans_eq
      (by rw [← mul_assoc,← div_eq_mul_inv]))
  have h₀ := (r.before hj).trans ht.1
  have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h₀))
  have h₂ := pow_le_one₀ (tiny_pos b.p.i.length_pos).le (tiny_small hn) (n:=505)
  refine (hu (r.inputs hv.1.origin hj ht) (r.stationary hv.1.origin d.moving hj ht)).trans ?_
  refine (add_le_add ((hp b rfl hv r j hj t ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add h₂ h₁) (div_nonneg hA b.p.i.length_pos.le))) (mul_le_mul_of_nonneg_left hm hU)).trans_eq ?_
  ring

end Ordinary
end Critical.Shield.Method
