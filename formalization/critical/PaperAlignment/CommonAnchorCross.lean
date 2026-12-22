import PaperAlignment.CommonAnchorSite
import PaperAlignment.CommonAnchorMoments

/-! Simultaneous fixed-reference kinetic and variance estimates for two
admissible schemes and two masses on a common strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonAnchorCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}


open Reset.Comparison
variable {q' : Plan β} {m' : Method q'.setup}
variable {v' : Gauge W φ m' B M} {x' b : State}

theorem chord_anchor_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ R J : ℝ,
      ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L) (v' : Gauge W φ m' B L) {x z : State},
        N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x → Trajectory.Body.Safe β J L z →
        x.2 = z.2 → Through (v.sample x) P (-β*L) R → Through (v'.sample z) P (-β*L) R →
        ∀ b : State, (∀ i j, |G x i j - G b i j| ≤ β/256) →
        let D := Real.exp (-N/100)*(|x.1-z.1|+1)
        |v.frozenVar N (facePoint L x) b - v'.frozenVar N (facePoint L z) b| ≤ D ∧
        ∀ i j, |v.frozenMatrix N (facePoint L x) b i j -
          v'.frozenMatrix N (facePoint L z) b i j| ≤ D := by
  filter_upwards [paper_anchor_kernels W φ hu,eventually_gt_atTop (0:ℝ)] with B h hb
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' R J
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (anchor_moments W φ m m' B J R hu d.profiles
    d'.profiles (h q q' m m' d hh hd hδ d' hh' hd' hδ' (5*R+1) J (1/100)
      (by linarith only [hu]) (by norm_num) zero_lt_one le_rfl))
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (65536:ℝ)] with N h₀ hn
  intro L v v' x z hl hl' hx hz he ht ht' b hg
  have he' : G z = G x := by
    obtain ⟨a,u⟩ := x
    obtain ⟨a',v⟩ := z
    change u = v at he
    subst v
    rfl
  have hg' : ∀ i j, |G z i j - G b i j| ≤ β/256 := by rw [he'];exact hg
  obtain ⟨y,i,U,hi,hy,h₁,hU,hM,hV⟩ := v.anchor_site hb hu hn hl hl' hx ht hg
  obtain ⟨y',j,V,hj,hy',h₂,hV',hM',hV''⟩ := v'.anchor_site hb hu hn hl hl' hz ht' hg'
  rw [hM,hV,hM',hV'']
  exact hL L (h₀.trans hl) hl hl' v v' hx hz he hi hj hy hy' h₁ h₂ U V (hU.trans hV'.symm)

#print axioms chord_anchor_small

end Gauge
end Critical.Shield.Method.Vary
