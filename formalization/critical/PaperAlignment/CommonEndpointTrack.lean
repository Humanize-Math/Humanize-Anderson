import PaperAlignment.CommonEndpointRegular

/-! A trajectory meeting either face of a strip is strictly in its interior
at every intermediate time. Hence the scalar and matrix bounds extend
without changing the exponential rate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


theorem closed_power_interior
    (hs : ∀ t ∈ Icc a b, ClosedPowerSite W φ m B J R N L A η ε n x₀ (γ t))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    PowerSite W φ m B J R N L A η ε n x₀ (γ t) := by
  have hh := Trajectory.strip_time_strict hd
  have hab := (ht.1.trans ht.2).le
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hp,_,hg⟩ := hs t ht'
  exact ⟨⟨hp,(hs a ha).2.1.1.trans_lt (hh ha ht' ht.1),
    (hh ht' hb ht.2).trans_le (hs b hb).2.1.2⟩,hg⟩

theorem closed_power_variation {F : Input → ℝ} {V : ℝ} (hv : 0 ≤ V)
    (hc : v.Controls (PowerSite W φ m B J R N L A η ε n x₀) F V)
    (hs : ∀ t ∈ Icc a b, ClosedPowerSite W φ m B J R N L A η ε n x₀ (γ t))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t)
    (hf : ContinuousOn (F ∘ (fromPaper ∘ γ)) (Icc a b)) :
    eVariationOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ≤ ENNReal.ofReal (V*(b-a)) := by
  apply Trajectory.closed_strip_variation hv (fun _ => hf)
  intro x y hx hy _
  have hi {t} (ht : t ∈ Icc x y) : t ∈ Ioo a b :=
    ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
  apply hc.2 γ (fun t ht => closed_power_interior hs hd t (hi ht))
  intro t ht
  exact (hd t (Ioo_subset_Icc_self (hi ht))).hasDerivAt
    (Icc_mem_nhds (hi ht).1 (hi ht).2)

theorem ClosedPowerRegular.bounds (hc : ClosedPowerRegular W φ m B J R N ε)
    (hw : PowerWindow W φ m B J R N ε) (s : Gauge W φ m B A)
    (he : ⌊A⌋₊ = n) (ha : N ≤ A)
    (hs : ∀ t ∈ Icc a b, ClosedPowerSite W φ m B J R N L A η ε n x₀ (γ t))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t)
    (hab : a < b) (t : ℝ) (ht : t ∈ Icc a b) :
    matrixCube (s.frozenMatrix N (fromPaper (γ t)) x₀) (1/64) ∧
      1/(8*N) ≤ s.frozenVar N (fromPaper (γ t)) x₀ := by
  have hh (u) (hu : u ∈ Ioo a b) :
      matrixCube (s.frozenMatrix N (fromPaper (γ u)) x₀) (1/64) ∧
        1/(8*N) ≤ s.frozenVar N (fromPaper (γ u)) x₀ := by
    obtain ⟨hi,hg⟩ := closed_power_interior hs hd u hu
    exact (hw s he ha (by simpa [fromPaper] using hi.2.1.le)
      (by simpa [fromPaper] using hi.2.2) hi.1.1 x₀ hg).2.2
  obtain ⟨hv,hm⟩ := hc s he ha L η x₀
  have hg : ContinuousOn γ (Icc a b) := fun u hu => (hd u hu).continuousWithinAt
  have hx : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  constructor
  · intro i j
    have hm' := ((hm i j).comp hg hs t ht).mono Ioo_subset_Icc_self
    exact ContinuousWithinAt.closure_le hx
      ((hm'.sub continuousWithinAt_const).abs) continuousWithinAt_const
      (fun u hu => (hh u hu).1 i j)
  exact ContinuousWithinAt.closure_le hx continuousWithinAt_const
    ((hv.comp hg hs t ht).mono Ioo_subset_Icc_self) (fun u hu => (hh u hu).2)

end Critical.Shield.Method.Vary
