import PaperAlignment.ShapeDriftTrials
import PaperAlignment.ShapeDriftFlat

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance instDriftBlindF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instDriftBlindP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 710000
local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {cap : ℝ}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}
open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}
open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ => True)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
variable {ζ₀ : Depth}
open PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
open scoped ENNReal

open Point.High
def DriftCounterexample (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (L B D d : ℝ) :=
  ∃ (χ : ℕ → UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True))
    (z : ℕ → Space Ω) (r : Series v z) (ρ : ℕ → ℝ),
    (∀ n, (v n).p.Origin Wn (χ n) (L+1) B) ∧ Sparse Wn v z ∧ Matrices v ∧ Tendsto (fun n => (v n).j) atTop atTop ∧
    FlatLimit r ∧ ∀ n, 0 < ρ n ∧ ρ n ≤ (v n).radius ∧ (v n).radius ≤ 2*ρ n ∧
      z n ∈ falsePeaks v ρ D d n

theorem no_drift_counterexample (ht : TalentiSharpSobolev4) (hD : 0 < D) (hd : 0 < d) :
    ¬DriftCounterexample Wn m L B D d := by
  rintro ⟨χ,v,z,r,ρ,hr₀,h₀,hg,hj,h,hh⟩
  obtain ⟨l,τ,Y,X,X',hl,ha,hx,hx',hd'⟩ := high_slots hg hD hh
  have hr n : (v (l n)).p.Origin Wn (χ (l n)) (L+1) B := hr₀ (l n)
  have hh' : FlatLimit (r.sub hl) := h
  have hp := ha.vary_limit (χ:=χ ∘ l) hh' ht (h₀.sub hl) hr (hj.comp hl.tendsto_atTop) hx hx'
  exact (not_le.mpr hd) (ge_of_tendsto hp (.of_forall fun n => (hd' n).le))

theorem DriftPeaks.counterexample (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ)
    (a : Reference v) (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hp : m.Profiles)
    (s : Alarm.Schedule v) {X : ℕ → Space Ω → ℕ → ℝ}
    (hx : Exterior (supply P) (length v) (64*ζ₀.val) U X)
    (hd : Changes v (ticket (64*ζ₀.val)) s.a s.pos X) : DriftCounterexample Wn m L B D d := by
  obtain ⟨cf,hcf⟩ := hd.faults
  obtain ⟨t,z,halong,hfocus,hsilent,hflash⟩ := p.clean hk hq a hc hp hx s.target (cheap_ticket cf)
  have he (n) := (p.valid n).observed.1.origin
  obtain ⟨g,hg,⟨r⟩⟩ := vary_select_series (χ:=χ ∘ t) (b := v ∘ t) (fun n => he (t n)) z
  let f := t ∘ g
  have hf : StrictMono f := halong.mono.comp hg
  have ha := sub_along halong hg
  have hsp := (hfocus.sub hg).sparse p.sizes hf
  have hm := a.matrices.sub hf
  have ht := p.deep.comp hf.tendsto_atTop
  have ho n := he (f n)
  have hp := Series.vary_weighted_moved (χ:=χ ∘ f) ho ht hm hsp s.pos s.small
    (hcf f (z ∘ g) hf ha.avoid r) (s.matching ha r)
  refine ⟨χ ∘ f,v ∘ f,z ∘ g,r,ρ ∘ f,ho,hsp,hm,ht,?_,?_⟩
  · intro l k
    exact (hsilent.sub hg).vary_equation (χ:=χ ∘ f) ho hsp ht hm (hp 0 l) k
  intro n
  exact ⟨(p.valid (f n)).positive,(p.valid (f n)).lower,(p.valid (f n)).upper,hflash (g n)⟩


theorem DriftPeaks.timed (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ)
    (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) (t : Timing v)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) :
    DriftCounterexample Wn m L B D d := by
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
  obtain ⟨r⟩ := AdmissibleRecord.shape_reference p.sizes (fun n => (h₀ n).1)
  have h₄ := h'.vanishing p.shape p.sizes h₀ hmv a hα h₁
  have h₅ := h'.capped p.shape p.sizes h₀
  have hκ : Tendsto (fun n => 2*α n) atTop (𝓝 0) := by simpa using p.slow.const_mul 2
  have hH : (0:ℝ) ≤ (64*ζ₀.val) := by have := depth_pos ζ₀; positivity
  rcases hi with hi|hi
  · have h₆ := Boot.vary_size_record p.sizes (fun n => (h₀ n).1)
    let s := Flux.early t a hα le_rfl
    refine p.counterexample hk hq r hc hd s
      (vary_raw_exterior hH p.sizes r ho hκ p.shrinks s.left s.right) ?_
    exact Scan.vary_raw_changes p.shape hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
      hi t a hα h₁ le_rfl h₄ (Boot.vary_initial_ticket p.shape hd hl hb ho p.sizes hmv hi t s h₁
        hc r (by positivity) h₆)
  let step n := Classical.choice (Visit.after_start (v := v n) (ho n).regular (hi n))
  let s := Flux.late t a hα le_rfl p.sizes
  have ha := h.retained_anchors hb family p.shape p.sizes h₀ step
  have hm' : MassData step := ha.mass p.shape ho p.sizes r.near (by intro n; rw [r.symbol]; rfl) r.clock
  let y := s.signs step (Faults.empty v M)
  refine p.counterexample hk hq r hc hd s
    (vary_later_exterior y p.shape ho hmv p.sizes hm hp hm' hH hκ p.shrinks) ?_
  exact Scan.vary_cut_changes p.shape hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
    step t a hα h₁ le_rfl h₄

theorem DriftPeaks.failure (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)
    (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) : DriftCounterexample Wn m L B D d := by
  obtain ⟨κ,hκ,hquiet⟩ := segment_quiet_masks h hl hb family hc hT hh hk hK hk'
  have hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ := by
    filter_upwards [p.sizes.eventually hquiet] with n hn
    obtain ⟨ho,hs,hw⟩ := (p.valid n).observed
    obtain ⟨t,ht,heq⟩ := p.shape n
    rw [heq] at ho ⊢
    exact hn ht rfl ho _ (v n).inside.le hs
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
      DriftCounterexample Wn m L B D d :=
    (p.sub (hρ.comp ht)).timed hκ ((hρ.comp ht).tendsto_atTop.eventually hq) h hl hb family
      hc (hm.comp ht.tendsto_atTop) hp (restrictTiming htim ht) hi
  by_cases hx : ∃ᶠ n in atTop, (v (u n)).site.microscopic
  · obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop hx
    exact he t ht (.inl hi)
  obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
  exact he t ht (.inr hi)


theorem segment_peaks_controlled (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    SegmentPeaksControlled ζ₀ Wn φ ψ m L B J cap := by
  by_contra hn
  obtain ⟨D,d,χ,v,U,ρ,α,hD,hd,p⟩ := drift_peaks hn
  exact no_drift_counterexample hT hD hd (p.failure h hl hb family hc hT hh hk hK hk')

end Critical.Shield.Spatial.Deep
end
