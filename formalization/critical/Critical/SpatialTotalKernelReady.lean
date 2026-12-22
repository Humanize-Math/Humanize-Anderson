import Critical.SpatialKernelReady
import Critical.SpatialTotalKernelSample

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalKernelReadyF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalKernelReadyP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


variable {ζ₀ : Depth}

theorem RunPeaks.timed (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn φ (v n).p (v n).j κ)
    (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) (t : Timing v)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) :
    Counterexample Wn φ m L B D d := by
  obtain ⟨e',h'⟩ := h.prefix
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hd := family.profiles
  have hmv := family.moving
  have hz : 0 < min e'.z 1 := lt_min e'.top zero_lt_one
  have hu : min e'.z 1 ≤ 1 := min_le_right _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₀ n := (p.valid n).observed
  have ho n := (h₀ n).1.origin
  obtain ⟨r⟩ := AdmissibleRecord.reference p.sizes (fun n => (h₀ n).1)
  have h₄ := h'.vanishing p.sizes h₀ hmv a hα h₁
  have h₅ := h'.capped p.sizes h₀
  have hκ : Tendsto (fun n => 2*α n) atTop (𝓝 0) := by simpa using p.slow.const_mul 2
  have hH : (0:ℝ) ≤ (64*ζ₀.val) := by have := depth_pos ζ₀; positivity
  rcases hi with hi|hi
  · have h₆ := Boot.size_record p.sizes (fun n => (h₀ n).1)
    let s := Flux.early t a hα le_rfl
    refine p.counterexample hk hq r hc hd s
      (raw_exterior hH p.sizes r ho hκ p.shrinks s.left s.right) ?_
    exact Scan.raw_changes hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
      hi t a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho p.sizes hmv hi t s h₁
        hc r (by positivity) h₆)
  let step n := Classical.choice (Visit.after_start (v := v n) (ho n).regular (hi n))
  let s := Flux.late t a hα le_rfl p.sizes
  have ha := h.retained_anchors hb family p.sizes h₀ step
  have hm' : MassData step := ha.mass ho p.sizes r.near (by intro n; rw [r.symbol]; rfl) r.clock
  let y := s.signs step (Faults.empty v M)
  refine p.counterexample hk hq r hc hd s
    (later_exterior y ho hmv p.sizes hm hp hm' hH hκ p.shrinks) ?_
  exact Scan.cut_changes hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
    step t a hα h₁ le_rfl h₄

theorem RunPeaks.failure (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) : Counterexample Wn φ m L B D d := by
  obtain ⟨κ,hκ,hquiet⟩ := quiet_masks h hl hb family hc hT hh hk hK hk'
  have hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn φ (v n).p (v n).j κ := by
    filter_upwards [p.sizes.eventually hquiet] with n hn
    obtain ⟨ho,hs,hw⟩ := (p.valid n).observed
    exact hn rfl ho _ (v n).inside.le hs
      (fun i hi => hw i (hi.trans_le (Nat.le_succ _)))
  have hm (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (p.valid n).observed.1.origin.regular.margin _ (v n).inside
  obtain ⟨γ,hγ,σ,hσ,hγt⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  obtain ⟨M,hM,ξ,hξ,hm⟩ := isCompact_Icc.tendsto_subseq (fun n => hm (σ n))
  let u := σ ∘ ξ
  have hρ := hσ.comp hξ
  have hγ' : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr
    (add_pos zero_lt_one q.setup.ratio)) hγ.1
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  have htim : Timing (v ∘ u) :=
    ⟨γ,hγ',hγt.comp hξ.tendsto_atTop,p.deep.comp hρ.tendsto_atTop⟩
  have he (t : ℕ → ℕ) (ht : StrictMono t)
      (hi : (∀ n, (v (u (t n))).site.microscopic) ∨ (∀ n, ¬ (v (u (t n))).site.microscopic)) :
      Counterexample Wn φ m L B D d :=
    (p.sub (hρ.comp ht)).timed hκ ((hρ.comp ht).tendsto_atTop.eventually hq) h hl hb family
      hc (hm.comp ht.tendsto_atTop) hp (restrictTiming htim ht) hi
  by_cases hx : ∃ᶠ n in atTop, (v (u n)).site.microscopic
  · obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop hx
    exact he t ht (.inl hi)
  obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
  exact he t ht (.inr hi)

end Critical.Shield.Spatial.Deep

