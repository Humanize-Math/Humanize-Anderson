import Critical.SpatialKernelTrial

/-! A sequence of failed local estimates. The conditioning event
does not need to be fixed in advance, nor must its centre coincide
with the selected mesh centre. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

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

def falsePeaks (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (ρ : ℕ → ℝ)
    (D d : ℝ) (n : ℕ) := flash (v n) (ρ n) (D+2) d

structure RunPeaks (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (D d : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (U : ℕ → Set (Space Ω)) (ρ α : ℕ → ℝ) : Prop where
  valid : ∀ n, Challenge Wn φ m L B J rates D d (α n) (v n) (U n) (ρ n)
  sizes : Tendsto (length v) atTop atTop
  positive : ∀ n, 0 < α n
  small : ∀ n, α n ≤ 1/2
  slow : Tendsto α atTop (𝓝 0)

theorem run_peaks
    (h : ¬PeaksControlled Wn φ m L B J (rates.height φ β J)) :
    ∃ D d v U ρ α, 0 < D ∧ 0 < d ∧ RunPeaks Wn φ m L B J rates D d v U ρ α := by
  unfold PeaksControlled at h
  obtain ⟨D,h⟩ := not_forall.mp h
  obtain ⟨d,h⟩ := not_forall.mp h
  obtain ⟨hD,h⟩ := _root_.not_imp.mp h
  obtain ⟨hd,h⟩ := _root_.not_imp.mp h
  let α (n : ℕ) := 1/((n:ℝ)+1)/2
  have hp (n) : 0 < α n := by unfold α; positivity
  have hh (n : ℕ) : ∃ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
      (U : Set (Space Ω)) (s : ℝ),
      (n:ℝ) ≤ v.p.i.length ∧ Challenge Wn φ m L B J rates D d (α n) v U s := by
    obtain ⟨N,hN,he⟩ := frequently_atTop.mp
      (not_eventually.mp (not_and.mp (not_exists.mp h (α n)) (hp n))) (n:ℝ)
    push_neg at he
    obtain ⟨a,j,t,he,ha,hf,hs,hc,h⟩ := he
    obtain ⟨v,E,s,hv,hv'⟩ := challenge (hp n) ha hf hs hc.1 h
    exact ⟨v,E,s,hN.trans_eq (hv.trans he).symm,hv'⟩
  choose v U ρ hv hh using hh
  refine ⟨D,d,v,U,ρ,α,hD,hd,hh,tendsto_atTop_mono hv tendsto_natCast_atTop_atTop,hp,?_,?_⟩
  · intro n
    exact div_le_div_of_nonneg_right (div_le_self zero_le_one
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by norm_num)
  simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)

namespace RunPeaks
variable (p : RunPeaks Wn φ m L B J rates D d v U ρ α)

include p

theorem sub {t : ℕ → ℕ} (ht : StrictMono t) :
    RunPeaks Wn φ m L B J rates D d (v ∘ t) (U ∘ t) (ρ ∘ t) (α ∘ t) :=
  ⟨fun n => p.valid (t n),p.sizes.comp ht.tendsto_atTop,fun n => p.positive (t n),
    fun n => p.small (t n),p.slow.comp ht.tendsto_atTop⟩

theorem occupied : Occupied (supply P) (length v) α 64 U (falsePeaks v ρ D d) :=
  ⟨p.sizes,p.slow,fun n => (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (-64:ℝ) ≤ -48) (v n).p.i.length_pos.le)).trans
      (p.valid n).large,fun n => (p.valid n).joint⟩

theorem shrinks (n : ℕ) : Shrink Wn φ (v n) (U n) (2*α n) := by
  obtain ⟨x,hx⟩ := (p.valid n).reads
  have he : aperture (2*α n) = α n := by
    unfold aperture
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),min_eq_left (p.small n)]
  refine shrink_event (v n) (mul_pos (by norm_num) (p.positive n))
    (x := x) (by rwa [he]) ?_
  intro h
  have hh := (p.valid n).large
  rw [h,measureReal_empty] at hh
  exact not_lt_of_ge hh (Real.exp_pos _)

theorem deep : Tendsto (fun n => (v n).j) atTop atTop :=
  shrink_deep (fun n => (p.valid n).observed.1.origin)
    (show Tendsto (fun n => 2*α n) atTop (𝓝 0) by simpa using p.slow.const_mul 2)
    p.shrinks

end RunPeaks
end Critical.Shield.Spatial
