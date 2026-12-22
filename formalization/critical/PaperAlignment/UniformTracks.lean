import PaperAlignment.UniformSite
import PaperAlignment.UniformRange
import PaperAlignment.TargetUnique
import PaperAlignment.SecantFree
import PaperAlignment.MassInput

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformTracksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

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



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}

variable {hb : β ≤ 1/100000000} {K₀ : ℝ}


def NaturalFlows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ J in atTop,
    ∃ θ M S : ℝ, ∃ E > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ p z : State, CouplingMatrix β L p → CouplingMatrix β L z →
        ∀ u : ℝ, |u| < R →
        (∃ c, v.TargetTrack J R T u p z c ∧
          ∀ t ∈ Icc (0:ℝ) 1,
            let f := fun y => Chord.atMass p z (t,y)
            v.lastHeight (f (c t)) = (f (c t)).2.1^2 * u ∧
            ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t) ∧
        ∀ c : ℝ → ℝ, v.TargetTrack J R T u p z c →
        ∀ k : ℕ, ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
          ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
          v.NaturalBound p z c k i n r E θ M S

theorem natural_flows
    (hf : SecantFamilies W φ m B hb)
    (hfree : Trajectory.Chart.FreeFamily W φ m B)
    (htr : ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧
           ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T)
    (hrates : ∀ᶠ R in atTop, RawJumpRates W φ m B R ∧ Board.ConstantTrialRates W φ m B R) :
    NaturalFlows W φ m B := by
  filter_upwards [hf,hrates,htr] with R hR ⟨hju,htr⟩ htg
  filter_upwards [hR,htg] with T ⟨K₀,hK₀,hw⟩ htar
  let C := K₀
  let Q := max 1 (max (400*C*(1024/β^2)/1601) (768*(48*(1024/β^2))/1601))
  have hQ : 1 ≤ Q := le_max_left _ _
  have hq : 400*C*(1024/β^2)/1601 ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 768*(48*(1024/β^2)) ≤ 1601*Q := by
    have hh : 768*(48*(1024/β^2))/1601 ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hh]
  have hp := hw C le_rfl Q hQ (by linarith only [hq])
  have hrw := uniform_ranges hju htr hc hb
  filter_upwards [hp,hrw,htar,hfree R,eventually_gt_atTop (0:ℝ)]
    with J ⟨A,hA⟩ ⟨θ,M₁,S,P₀,V,hV,hw₀⟩ ⟨A',hA',hv⟩ hf' hJ
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [show Real.sqrt = fun x : ℝ => x^(1/2:ℝ) from funext Real.sqrt_eq_rpow] using
      tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (hv.and hf')
  have hvp : 0 < V := by linarith only [hV]
  have hqp := zero_lt_one.trans_le hQ
  refine ⟨θ,M₁,S,(1+V)*(1601*(Q*2)),by positivity,?_⟩
  filter_upwards [hA,hw₀,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop L₀,
    hsqrt.eventually (eventually_ge_atTop (4800*R))]
    with N ha hgrid hN hL hR₀ L v hl hu p z hx hz u hρ
  obtain ⟨hch,hfree'⟩ := hL₀ L (hL.trans hl)
  have w := ha v hl hu
  have hx' := hx.unit_mass w.strip.region.small (hN.trans hl) hJ
  have hz' := hz.unit_mass w.strip.region.small (hN.trans hl) hJ
  obtain ⟨d,hd,hd'⟩ := (hch v).target_mass hA' hx' hz' hρ
  refine ⟨⟨d,hd,hd'⟩,?_⟩
  intro c hc k i hi
  obtain ⟨hw',htr'⟩ := hgrid v hl
  exact w.natural_bound (p:=(1,p.2)) (z:=(1,z.2)) hw' htr' hV (by linarith only [hN]) hx' hz' hc hi hρ hR₀
    (hfree' v) (d₀:=d) (fun t ht => (hd' t ht).2)

end Gauge
end Critical.Shield.Method.Vary
