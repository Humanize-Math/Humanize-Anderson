import PaperAlignment.ShapeDriftBlind
import PaperAlignment.ShapeDriftSites

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance instDriftScarceF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instDriftScarceP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem segment_flagged_at (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) (hR : 0 < R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ M in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
      ∀ {a : Course (Space Ω) m} {j : ℕ} {T : ℝ}, a.i.length = M →
      AdmissibleRecord Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a T j → priorSafe a P j →
      withinCap a P (cap*a.i.variance) j →
      Few (supply P) (flagged a Wn j T R) (ζ₀.val*a.i.length) H := by
  obtain ⟨D,hd,hs⟩ := segment_sites Wn φ ψ m d.profiles hl hb
  obtain ⟨κ,hκ,hq⟩ := segment_quiet_masks h hl hb d hc hT hh hk hK hk'
  obtain ⟨n,hn⟩ := steps_separate ((D+R+3)*Real.sqrt R) (aperture_pos hκ)
  refine ⟨limitCount n (κ/2/ζ₀.val),by unfold limitCount; positivity,?_⟩
  filter_upwards [hs,hq,mask_budget (ζ₀:=ζ₀) (Ω := Ω) q R hκ,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount (κ/2/ζ₀.val):ℝ)] with M h₁ h₂ h₃ hm hm'
  intro tₛ htₛ a j T he ha hf hp hw
  obtain ⟨hv,hb'⟩ := scales ha
  have hg := mask_packets hf.bound hR hd hκ (h₁ htₛ (hv.trans he) ha.origin)
    (h₂ htₛ he ha j hf.bound hp hw) (h₃ he (a.i.length_pos.le.trans_eq hv.symm) (hv.trans he).le) T
  exact hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) (half_pos hκ)
    (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn T)

theorem shape_peak_packets (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hb : 0 < b) (hγ : 0 < γ) (hγ' : γ ≤ c/2) (hd : 0 < d) (hK : 0 < K) :
    ∃ D δ L : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ {φ : UnitTorusMollifier} {a : Course (Space Ω) m} {j : ℕ} {T κ : ℝ},
      (∀ i, a.τ ≤ quarterTime T i →
        Represented Wn φ a (lastAt a.r j (stepRadius T i ^ 2)) (stepRadius T i) A C c) →
      QuietPeaks ζ₀ Wn φ a j T D δ κ →
      Packets ζ₀ Wn φ a T L κ κ (highSlot a j T b γ d K) := by
  obtain ⟨D,d',hD,hd',hp⟩ := peak_constants hC hc hb hγ hγ' hd hK
  obtain ⟨r,_,hcost⟩ := small_tail hc (by positivity : 0 < d'/4) C
  let R := max A r
  have hcost' : C*Real.exp (-(c*R)) ≤ d'/4 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right A r) hc.le)))
    hC.le).trans hcost
  refine ⟨D,d'/4,2*(R+D),hD,by positivity,?_⟩
  intro φ a j T κ hmodel hq x i hτ s
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (s^2)) s y
  · obtain ⟨l,hl,hw,hpadding,Y,hY,hf,he⟩ := hmodel i hτ
    obtain ⟨E,hreads,hgets,hgives⟩ :=
      peak_cut hA hD (step_pos T i) hd' (le_max_left A r) hcost' hY hf hl hw hpadding
        x Wn (a := a)
    refine ⟨E,hreads,?_,?_⟩
    · intro U hU
      refine (measureReal_mono (Set.inter_subset_inter ?_ Set.Subset.rfl)).trans (hq i hτ x U hU)
      intro z hz
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,hy,by rw [he y hy]; exact hgives z hz⟩
    intro y hy z h
    obtain ⟨_,w,u,hw,hu,hh⟩ := h
    unfold LocalSlot at hh
    push_neg at hh
    obtain ⟨p,q,hpq⟩ := hh
    apply hgets
    rw [he w hw] at hpq
    refine hp (step_pos T i) (hY.size _) x u ?_ p q hpq
    rw [dist_comm] at hu
    exact (dist_triangle u y x).trans ((add_le_add hu hy).trans_eq (by ring))
  refine ⟨∅,.inl rfl,?_,?_⟩
  · intro U hU
    simp only [Set.empty_inter,measureReal_empty]
    positivity
  rintro y hy z ⟨_,w,u,hw,_⟩
  exact (hx ⟨w,hw⟩).elim

def SegmentScarceAt (ζ₀ : Depth) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) : Prop :=
  ∃ γ₀ > (0:ℝ), ∀ b γ d K : ℝ, 0 < b → 0 < γ → γ ≤ γ₀ → 0 < d → d ≤ 1 → 1 ≤ K →
    ∃ H : ℝ, ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
      ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j → priorSafe a P j →
      nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      Rare ζ₀ a W j t b γ d K H

theorem segment_scarcity (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    SegmentScarceAt ζ₀ Wn φ ψ m L B J cap := by
  have hpeak := segment_peaks_controlled h hl hb family hc hT hh hk hK hk'
  obtain ⟨A,C,c,hA,hC,hc',hmodel⟩ := segment_represented Wn φ ψ m family.profiles L B
  refine ⟨c/2,half_pos hc',?_⟩
  intro b γ d R hb' hγ hγ' hd _ hR
  have hp := zero_lt_one.trans_le hR
  obtain ⟨H,_,hflag⟩ := segment_flagged_at h hl hb family hc hT hh hk hK hk' hp
  obtain ⟨D,δ,Q,hD,hδ,henv⟩ := shape_peak_packets (ζ₀:=ζ₀) (Wn := Wn) (m := m)
    hA hC hc' hb' hγ hγ' hd hp
  obtain ⟨κ,hκ,hquiet⟩ := hpeak D δ hD hδ
  obtain ⟨n,hn⟩ := steps_separate Q hκ
  refine ⟨H + limitCount n (κ/ζ₀.val),?_⟩
  filter_upwards [hmodel,hflag,hquiet,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount (κ/ζ₀.val):ℝ)] with M h₁ h₂ h₃ hm hm'
  intro tₛ htₛ a j t he ha hf hsafe hcap
  obtain ⟨hv,hb'⟩ := scales ha
  have hg := henv (fun _ hτ => h₁ htₛ (hv.trans he) ha hf hτ) (h₃ htₛ he ha hf hsafe hcap)
  exact rare_pair ((hm.trans_eq he.symm).trans
    (le_mul_of_one_le_left a.i.length_pos.le ζ₀.property)) (h₂ htₛ he ha hf hsafe hcap.1)
    (hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) hκ
      (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn t))

end Critical.Shield.Spatial.Deep
end
