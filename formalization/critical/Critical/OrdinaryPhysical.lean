import Critical.OrdinaryFirstBound

/-! Full first cumulant and projected second cumulant on the retained prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem first_full (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        fullCost μ₀ (r.field j t) t physicalMeanEndpointOrder ≤ C/N := by
  obtain ⟨C,hC,hc⟩ := first_bound (scope:=scope) h hb d
  obtain ⟨D,_,hD,_,hd⟩ := cumulants (scope:=scope) h hb d
  obtain ⟨A,hA,ha⟩ := restore_first
  refine ⟨C + A*D,by positivity,?_⟩
  filter_upwards [hc,hd] with N hf hh
  intro b hN hv r j hj t ht
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj ht)
  have h₀ := hf b hN hv r j hk t hy (face_le_cut hj ht)
  have h₁ := (hh b hN hv j hk t hy).1.2
  rw [MeanPath.level,retained_field hv.1.origin r hj ht] at h₁
  rw [MeanPath.value,retained_field hv.1.origin r hj ht] at h₀
  refine (ha (r.inputs hv.1.origin hj ht) (r.stationary hv.1.origin d.moving hj ht)).trans ?_
  exact (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hA)).trans_eq (by ring)

theorem second_projected (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Mean.pairCost μ₀ (r.field j t) t ≤ C/N * (Real.exp (-(t-r.logRadius 0)/2) + N⁻¹) := by
  obtain ⟨C,hC,hc⟩ := first_bound (scope:=scope) h hb d
  obtain ⟨D,hD,hd⟩ := pair_estimate (scope:=scope) h hb d
  refine ⟨D*(1+C),by positivity,?_⟩
  filter_upwards [hc,hd] with N hf hh
  intro b hN hv r j hj t ht
  subst N
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj ht)
  have hl := face_le_cut hj ht
  have hp := b.p.i.length_pos
  have hq := hh b rfl hv r j hk t hy hl _ (div_nonneg hC hp.le)
    (fun i hi y hw he => hf b rfl hv r i (hi.trans hk) y hw (he.trans hl))
  have ho : b.p.r.logPoint 0 = r.logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
  rw [MeanPath.weight,retained_field hv.1.origin r hj ht,ho,
    show tiny b.p.i.length^1024 = b.p.i.length⁻¹^2 by rw [← tiny_512 hp,← pow_mul]] at hq
  refine hq.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ D*C*b.p.i.length⁻¹*Real.exp (-(t-r.logRadius 0)*2⁻¹) by positivity]

end Ordinary
end Critical.Shield.Method
