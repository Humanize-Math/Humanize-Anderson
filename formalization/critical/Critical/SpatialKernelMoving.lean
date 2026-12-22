import Critical.SpatialKernelSites
import Critical.SpatialKernelPair

/-! Detect the kernel in the free limiting equation.  In a zero-profile
window the real and imaginary parts vanish after spatial normalization. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

variable {X X' : ℕ → UnitTorus} {Y : ℕ → Contact (Space Ω) β} {ρ : ℕ → ℝ}

theorem MovingSlots.limit (a : MovingSlots v ρ Y τ) (h : FlatLimit r)
    (ht : TalentiSharpSobolev4) (h₀ : Sparse Wn v z)
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hx : NearSite v X) (hx' : NearSite v X') :
    Tendsto (fun n => (Y n).S^2 *
      ‖(Y n).rawKernel (le_refl (1/4:ℝ)) (z n) (X n,X' n)‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period h₀.large (fun n => (hr n).high)
  let s := r.testing hp hj 0 (le_refl (0:ℝ))
  obtain ⟨ξ,hh⟩ := hx
  obtain ⟨ξ',hh'⟩ := hx'
  obtain ⟨l,hl,hl'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh
  obtain ⟨p,hp',hk'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh'
  have ha := a.load hp l hl hl'
  have hb := a.solution ht h s hr p hp' hk'
  rw [← h.heat ht a.positive p] at hk'
  have hc := ha.tracks hr hp hb hk'
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun n => raw_bound _ _ (a.upper n) _ _) ?_
  simpa only [norm_zero] using hc.norm

theorem no_counterexample (ht : TalentiSharpSobolev4) (hD : 0 < D) (hd : 0 < d) :
    ¬Counterexample Wn φ m L B D d := by
  rintro ⟨v,z,r,ρ,h₀,hg,hj,h,hh⟩
  obtain ⟨l,τ,Y,X,X',hl,ha,hx,hx',hd'⟩ := high_slots hg hD hh
  have hr n : (v (l n)).p.Origin Wn φ (L+1) B := (v (l n)).allowed
  have hh' : FlatLimit (r.sub hl) := h
  have hp := ha.limit hh' ht (h₀.sub hl) hr (hj.comp hl.tendsto_atTop) hx hx'
  exact (not_le.mpr hd) (ge_of_tendsto hp (.of_forall fun n => (hd' n).le))

end Critical.Shield.Spatial
