import PaperAlignment.SecantAcrossError
import PaperAlignment.SecantRawResult

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantMixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]

def MixedSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ _T : ℝ in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), 2*ξ+δ ≤ ε → ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v'.ReadingDomain N J R ε b →
        v.crossError v' N p z b ≤
          D*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/800)*N)

variable {q₁ : Plan β} {m₁ : Method q₁.setup}

theorem mixed_secants {hb : β ≤ 1/100000000}
    (hf : SecantFamilies W φ m B hb) (hs : FullSecants W φ m B δ ξ)
    (hg : ∀ᶠ L in atTop, Nonempty (Gauge W φ m B L))
    (hc : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ ε > (0:ℝ),
      ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L), N ≤ L → L ≤ 2*N →
        v.CrossBudget v' N J R ε)
    (hc' : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ ε > (0:ℝ),
      ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m₁ B L), N ≤ L → L ≤ 2*N →
        v.CrossBudget v' N J R ε) :
    MixedSecants W φ m' m₁ B δ ξ := by
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hg
  filter_upwards [hf,hs,hc,hc'] with R h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂] with T ⟨K,_,hk⟩ h₁
  obtain ⟨Q,hQ,hq⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (400*K*(1024/β^2)/1601))).exists
  filter_upwards [hk K le_rfl Q hQ (by linarith only [hq]),h₁,h₃,h₄]
    with J ⟨A,hA⟩ h₁ h₃ h₄ ε he hε
  obtain ⟨D,hD,hd⟩ := h₁ ε he hε
  refine ⟨D,hD,?_⟩
  filter_upwards [hA,hd,h₃ ε he,h₄ ε he,eventually_ge_atTop L₀,eventually_ge_atTop (1600:ℝ)]
    with N ha hd hc hc' hN hn
  intro L v' v₁ hl hu b p z hp hz
  obtain ⟨v⟩ := hL L (hN.trans hl)
  have w := (ha v hl hu).strip
  obtain ⟨x,hx,heq⟩ := w.replace_point hp
  obtain ⟨y,hy,heq'⟩ := w.replace_point hz
  have hn' : 2 ≤ N := by linarith only [hn]
  have h₀ := (hc' v v₁ hl hu).exchange v' hn' hy hz heq' p
  have h₁ := (hc v v' hl hu).exchange v hn' hx hp heq y
  rw [cross_comm v v',cross_comm v v] at h₁
  have hd' := hd v hl hu b x y hx hy
  have hsub {a c : State} (h : a.2 = c.2) : clock a = clock c ∧ kinetic a = kinetic c := by
    have hh : kinetic a = kinetic c := congrArg Prod.snd h
    refine ⟨?_,hh⟩
    change 2*Real.pi^2/a.2.1^2 * root (kinetic a) = 2*Real.pi^2/c.2.1^2 * root (kinetic c)
    rw [hh,h]
  rw [(hsub heq).1,(hsub heq).2,(hsub heq').1,(hsub heq').2] at hd'
  change v.crossError v N x y b ≤ _ at hd'
  have ht : Real.exp (-(2*(1/400))*N) ≤ Real.exp (-(1/400)*N) :=
    Real.exp_le_exp.mpr (by linarith only [hn])
  have ht' : 3*Real.exp (-(1/400)*N) ≤ Real.exp (-(1/800)*N) := by
    rw [show -(1/800)*N= N/800 + -(1/400)*N by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn,Real.add_one_le_exp (N/800)])
      (Real.exp_pos _).le
  linarith only [h₀,h₁,hd',ht,ht']

end Gauge
end Critical.Shield.Method.Vary
