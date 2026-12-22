import Critical.OrdinaryPairLayer

/-! Projected covariance on the physical mesh. The initial layer is
allowed to decay at half speed, with no power loss in the forcing term. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open MeanPath

def PairEstimate (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (i : ℕ) (t D : ℝ) : Prop :=
  ∀ U : ℝ, 0 ≤ U → (∀ l ≤ i, ∀ s ∈ a.r.arc l, s ≤ t → value a P l s ≤ U) →
    MeanPath.weight a P i t ≤ D/a.i.length*Real.exp (-(t-a.r.logPoint 0)/2) +
      D*tiny a.i.length^1024 + D/a.i.length*U

theorem pair_estimate (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j,
        t ≤ r.logRadius (r.k+1) → PairEstimate b.p P j t C := by
  obtain ⟨H,D,T,hH,hD,hT,hp⟩ := pair_layer (scope:=scope) h hb d
  obtain ⟨C,hC,hc⟩ := decay_rate (n:=2) (Or.inl rfl)
  obtain ⟨A,hA,hi⟩ := start_prices W φ m L J d.profiles hb
  have hk := q.setup.loss.pos
  refine ⟨fee A D H q.setup.loss.K T C,by unfold fee; positivity,?_⟩
  filter_upwards [hp,hi,steps (scope:=scope) h d (le_refl 2) (by decide) coarseCovarianceOrder,
    eventually_ge_atTop (1:ℝ)] with N hp hi he hn
  intro b ha hv r j hj t ht hu U hU hmean
  subst N
  have hs := hp b rfl hv r j hj t hu U hU hmean
  have hg := he b rfl hv
  have h₀ := (hi (b:=b) hv.1 rfl).1
  have hpos := b.p.i.length_pos
  have htiny := tiny_pos hpos
  have hd := step_charge hn hk.le ((full b).path_count hv.1.origin hj)
  have hy := full_arc (b:=b) hj ht
  have hx := (full b).mean_start_le hj
  have hh := hs.bound hg hv.1.origin d.moving hC hc (by positivity) hj le_rfl hy le_rfl
  have ho : b.p.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  rw [MeanPath.weight,track_field (full b) hv.1.origin hj hy,ho]
  exact hh.trans (layer_payment hn (sub_nonneg.mpr (hx.trans hy.1)) hU hC
    hA hD hH hk.le hT h₀ hd)

end Ordinary
end Critical.Shield.Method
