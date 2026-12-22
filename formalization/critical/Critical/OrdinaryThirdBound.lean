import Critical.OrdinaryThirdSpeed
import Critical.OrdinarySwitches

/-! No assumption on a sharpened initial third moment is required.
The initial loss is multiplied by a decaying factor. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryThirdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem third_bound (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ b.j, ∀ t ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1)),
        t ≤ r.logRadius (r.k+1) →
        fullCost μ₀ ((full b).field j t) t tripleOrder ≤
          C*tiny N^1024 + D*tiny N^1018*Real.exp (-(t-(full b).logRadius 0)) := by
  obtain ⟨A,hA,hp⟩ := third_speed (scope:=scope) h hb d
  obtain ⟨C,hC,hc⟩ := decay_rate (n:=3) (Or.inr rfl)
  obtain ⟨_,_,hi⟩ := start_prices W φ m L J d.profiles hb
  have hk := q.setup.loss.pos
  refine ⟨C*(q.setup.loss.K+A),C,by positivity,hC,?_⟩
  filter_upwards [hp,hi,steps (scope:=scope) h d (by decide : 2 ≤ 3) (by decide) tripleOrder,
    eventually_ge_atTop (1:ℝ)] with N hp hi he hn
  intro b ha hv r j hj t ht hu
  subst N
  have hs := hp b rfl hv r
  have hg := he b rfl hv
  have h₀ := (hi (b:=b) hv.1 rfl).2
  have htiny := tiny_pos b.p.i.length_pos
  have hd := step_charge hn hk.le ((full b).path_count hv.1.origin hj)
  have hh := hs.bound hg hv.1.origin d.moving hC hc (by positivity) hj ht hu
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le) hd) le_rfl) hC).trans_eq ?_)
  change C * (Real.exp (-(t-(full b).logRadius 0))*tiny b.p.i.length^1018 +
    q.setup.loss.K*tiny b.p.i.length^1024 + A*tiny b.p.i.length^1024) = _
  ring

end Ordinary
end Critical.Shield.Method
