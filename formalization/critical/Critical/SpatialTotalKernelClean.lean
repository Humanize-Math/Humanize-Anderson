import Critical.SpatialKernelClean
import Critical.SpatialTotalKernelEmpty

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalKernelCleanF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalKernelCleanP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}

open scoped ENNReal

variable {ζ₀ : Depth}

namespace RunPeaks
variable (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    {X : ℕ → Space Ω → ℕ → ℝ} {bad : ℕ → ℕ → Set (Space Ω)}
include p

theorem select (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn φ (v n).p (v n).j κ)
    (hx : Exterior (supply P) (length v) (64*ζ₀.val) U X) (F : ℕ → EuclideanRealL2)
    (hb : ∀ k, Cheap (supply P) (length v) (64*ζ₀.val) (bad k)) :
    ∃ (t : ℕ → ℕ) (ω : ℕ → Space Ω), Along F X bad t ω 0 ∧
      Silent (v ∘ t) ω ∧ ∀ n, ω n ∈ falsePeaks v ρ D d (t n) := by
  let G (k n : ℕ) := bad k n ∪ {z | 1/((Nat.unpair k).2+1:ℝ) < |X n z (Nat.unpair k).1|} ∪
    alert (v n) k
  have ht (k : ℕ) : OffBall.Small (supply P) U (falsePeaks v ρ D d) (G k) :=
    ((p.occupied.negligible (hb k)).union
      (p.occupied.exterior hx _ (by positivity))).union (p.silent hk hq k)
  obtain ⟨t,ω,ht,hω,hg⟩ := p.occupied.choose ht
  refine ⟨t,ω,⟨ht,by rw [norm_zero]; positivity,?_,?_⟩,?_,hω⟩
  · intro j
    rw [inner_zero_right]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨l,hl⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).exists
    filter_upwards [hg (Nat.pair j l)] with n hn
    simp only [G,Set.mem_union,Set.mem_setOf_eq,Nat.unpair_pair,not_or,not_lt] at hn
    rw [dist_zero_right,Real.norm_eq_abs]
    exact lt_of_le_of_lt hn.1.2 hl
  · exact fun j => (hg j).mono fun _ hn hh => hn (.inl (.inl hh))
  exact fun j => (hg j).mono fun _ hn hh => hn (.inr hh)

theorem clean (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn φ (v n).p (v n).j κ)
    (a : Reference v) (hc : Clipping Wn φ (64*ζ₀.val) B) (hp : m.Profiles)
    (hx : Exterior (supply P) (length v) (64*ζ₀.val) U X) (F : ℕ → EuclideanRealL2)
    (hb : ∀ k, Cheap (supply P) (length v) (64*ζ₀.val) (bad k)) :
    ∃ (t : ℕ → ℕ) (ω : ℕ → Space Ω), Along F X bad t ω 0 ∧
      Focus (fun n => (p.valid n).observed.1.origin) t ω ∧
      Silent (v ∘ t) ω ∧ ∀ n, ω n ∈ falsePeaks v ρ D d (t n) := by
  have hr n := (p.valid n).observed.1.origin
  obtain ⟨K,hK,y,hy⟩ := few Wn φ hp p.sizes hr (fun n => (p.valid n).observed.2.1) ((64*ζ₀.val)+1)
  let f (u : ℕ × ℕ) := if u.1 = 0 then bad u.2 else if u.1 = 1 then
    fun n => changed φ (Seed.copy Wn 0) B (v n).p.i else y.bad u.2
  have hh (j : ℕ) : Cheap (supply P) (length v) (64*ζ₀.val) (f (Nat.unpair j)) := by
    unfold f
    split
    · exact hb _
    split
    · exact hc.cheap p.sizes a hr
    obtain ⟨b,hb',ht⟩ := y.negligible (Nat.unpair j).2
    refine ⟨b,lt_trans (by unfold Alarm.rate; linarith only [depth_pos ζ₀]) hb',?_⟩
    filter_upwards [ht] with n hn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  obtain ⟨t,ω,ha,hs,he⟩ := p.select hk hq hx F hh
  have hav (i j : ℕ) : ∀ᶠ n in atTop, ω n ∉ f (i,j) (t n) := by
    simpa only [Nat.unpair_pair] using ha.avoid (Nat.pair i j)
  refine ⟨t,ω,⟨ha.mono,ha.size,ha.limit,fun j => hav 0 j⟩,⟨hav 1 0,K,hK,?_⟩,hs,he⟩
  intro l
  have hv : ∀ᶠ n in atTop, ω n ∉ y.bad l (t n) := hav 2 l
  filter_upwards [hv] with n hn
  rw [hy] at hn
  exact fun j hj => le_of_not_gt fun hu => hn ⟨j,hj,hu⟩

end RunPeaks

end Critical.Shield.Spatial.Deep

