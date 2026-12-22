import Critical.SpatialTotalKernelFinal
import PaperAlignment.ShapeDriftForbid

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance instDriftTrialsF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instDriftTrialsP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem segment_quiet_masks (h : SegmentPeelControl Wn φ ψ q m L B J cap rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ M in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = M →
      AdmissibleRecord Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → ∀ j ≤ a.r.k,
      priorSafe a P j → withinCap a P (cap*a.i.variance) j →
      QuietMasks ζ₀ Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a j κ := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.off_forbid hl hb d (by have := depth_pos ζ₀; positivity) hc hT hh hk hK hk'
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop T] with M hm
  intro tₛ htₛ a he ho j hj hp hcap l hl' u x A ha
  have hprev : priorSafe a P l := fun i hi => hp _ (hi.trans hl')
  let v : Visit (law P : Measure (Space Ω)) (fun _ => True) :=
    ⟨a,trivial,l,hl'.trans_le hj,u,fun i hi => (hprev i hi).safe⟩
  have hv : CappedRecord Wn q m L B J cap (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) v.p v.j :=
    ⟨ho,hprev,fun i hi => hcap i (hi.trans_le hl')⟩
  have h₂ := h₁ htₛ v A (hm.trans_eq he.symm) hv
  have h₀ : 0 ≤ Real.exp (-κ*a.i.length)*(supply P).real A :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  rw [inter_comm]
  rcases le_or_gt ((supply P).real A) (Real.exp (-(64*ζ₀.val)*a.i.length)) with hA|hA
  · exact (measureReal_mono Set.inter_subset_left).trans (hA.trans (le_add_of_nonneg_left h₀))
  have hne : A ≠ ∅ := by
    intro h
    rw [h,measureReal_empty] at hA
    exact lt_asymm (Real.exp_pos _) hA
  refine le_trans (le_of_not_ge ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact fun hf => h₂ ⟨hprev,shrink_event v hκ ha hne,hA.le,hf⟩


structure DriftChallenge (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J cap : ℝ)
    (D d κ : ℝ) (v : Visit (law P : Measure (Space Ω)) (fun _ => True))
    (E : Set (Space Ω)) (s : ℝ) : Prop where
  observed : CappedRecord Wn q m L B J cap φ v.p v.j
  positive : 0 < s
  lower : s ≤ v.radius
  upper : v.radius ≤ 2*s
  reads : ∃ x, Reads Wn φ v.p x (κ*v.radius) E
  large : Real.exp (-(48*ζ₀.val)*v.p.i.length) ≤ (supply P).real E
  joint : Real.exp (-κ*v.p.i.length)*(supply P).real E ≤
    (supply P).real (E ∩ flash v s (D+2) d)

theorem drift_challenge (hk : 0 < κ)
    (ha : AdmissibleRecord Wn φ q m L B J a) (hf : Face a T j)
    (hs : priorSafe a P j) (hc : withinCap a P (cap*a.i.variance) j)
    (he : ¬QuietPeaks ζ₀ Wn φ a j T D d κ) :
    ∃ (v : Visit (law P : Measure (Space Ω)) (fun _ => True)) (E : Set (Space Ω)) (s : ℝ), v.p.i.length = a.i.length ∧ DriftChallenge ζ₀ Wn φ m L B J cap D d κ v E s := by
  unfold QuietPeaks Bounds at he
  dsimp only at he
  push_neg at he
  obtain ⟨i,hi,x,E,hE,h⟩ := he
  let s := stepRadius T i
  let l := lastAt a.r j (s^2)
  have hl : l < j := before hf hi
  let v : Visit (law P : Measure (Space Ω)) (fun _ => True) :=
    ⟨a,trivial,l,hl.trans_le hf.bound,(a.r.tiles l).label x,
      fun i hi => (hs _ (hi.trans hl)).safe⟩
  have hpos : 0 < s := step_pos T i
  have hlow : s ≤ v.radius := Real.le_sqrt_of_sq_le
    (last_lt (r := a.r) (j := j) (s := s^2) (Nat.lt_succ_self l) hl).le
  have hup : v.radius ≤ 2*s := by
    have hu : a.τ ≤ s^2 := by
      rw [show s^2 = 3*quarterTime T i from step_sq _ _]
      exact hi.trans (le_mul_of_one_le_left (quarter_pos _ _).le (by norm_num))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    exact (a.r.drift _ (hl.trans_le hf.bound)).2.trans
      (mul_le_mul (by linarith only [q.setup.small]) (at_last j hu) (a.r.pos _).le (by norm_num))
  rw [Set.inter_comm] at h
  have hz : 0 ≤ Real.exp (-κ*a.i.length)*(supply P).real E :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  refine ⟨v,E,s,rfl,⟨ha,fun i hi => hs _ (hi.trans hl),fun i hi => hc _ (hi.trans_le hl)⟩,
    hpos,hlow,hup,⟨x,hE.mono (mul_le_mul_of_nonneg_left hlow hk.le)⟩,
    ((le_add_of_nonneg_left hz).trans h.le).trans (measureReal_mono inter_subset_left),
    ((le_add_of_nonneg_right (Real.exp_pos _).le).trans h.le).trans (measureReal_mono ?_)⟩
  refine Set.inter_subset_inter_right _ ?_
  rintro z ⟨y,hy,p,h₁,h₂,hp⟩
  have hx : dist x v.site.z ≤ v.radius := (a.r.tiles l).near x
  have hu (w : UnitTorus) (hw : dist w x < D*s) : dist w v.site.z < (D+2)*s :=
    (dist_triangle w x _).trans_lt ((add_lt_add_of_lt_of_le hw (hx.trans hup)).trans_eq (by ring))
  exact ⟨y,hy,p,hu _ h₁,hu _ h₂,hp⟩

def SegmentPeaksControlled (ζ₀ : Depth) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) : Prop :=
  ∀ D d : ℝ, 0 < D → 0 < d → ∃ κ > 0, ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
    a.i.length = M → AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j → priorSafe a P j →
      nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      QuietPeaks ζ₀ W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a j t D d κ

structure DriftPeaks (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J cap : ℝ)
    (χ : ℕ → UnitTorusMollifier)
    (D d : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ => True))
    (U : ℕ → Set (Space Ω)) (ρ α : ℕ → ℝ) : Prop where
  shape : OnSegment χ φ ψ
  valid : ∀ n, DriftChallenge ζ₀ Wn (χ n) m L B J cap D d (α n) (v n) (U n) (ρ n)
  sizes : Tendsto (length v) atTop atTop
  positive : ∀ n, 0 < α n
  small : ∀ n, α n ≤ 1/2
  slow : Tendsto α atTop (𝓝 0)

theorem drift_peaks
    (h : ¬SegmentPeaksControlled ζ₀ Wn φ ψ m L B J cap) :
    ∃ D d χ v U ρ α, 0 < D ∧ 0 < d ∧ DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α := by
  unfold SegmentPeaksControlled at h
  obtain ⟨D,h⟩ := not_forall.mp h
  obtain ⟨d,h⟩ := not_forall.mp h
  obtain ⟨hD,h⟩ := _root_.not_imp.mp h
  obtain ⟨hd,h⟩ := _root_.not_imp.mp h
  let α (n : ℕ) := 1/((n:ℝ)+1)/2
  have hp (n) : 0 < α n := by unfold α; positivity
  have hh (n : ℕ) : ∃ (tₛ : ℝ) (htₛ : tₛ ∈ Icc (0:ℝ) 1) (v : Visit (law P : Measure (Space Ω)) (fun _ => True))
      (U : Set (Space Ω)) (s : ℝ),
      (n:ℝ) ≤ v.p.i.length ∧ DriftChallenge ζ₀ Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m L B J cap D d (α n) v U s := by
    obtain ⟨N,hN,he⟩ := frequently_atTop.mp
      (not_eventually.mp (not_and.mp (not_exists.mp h (α n)) (hp n))) (n:ℝ)
    push_neg at he
    obtain ⟨tₛ,htₛ,a,j,t,he,ha,hf,hs,hc,h⟩ := he
    obtain ⟨v,E,s,hv,hv'⟩ := drift_challenge (hp n) ha hf hs hc.1 h
    exact ⟨tₛ,htₛ,v,E,s,hN.trans_eq (hv.trans he).symm,hv'⟩
  choose tₛ htₛ v U ρ hv hh using hh
  let χ n := TwoLoop.Return.FinitePart.segment φ ψ (tₛ n) (htₛ n)
  have hχ : OnSegment χ φ ψ := fun n => ⟨_,_,rfl⟩
  refine ⟨D,d,χ,v,U,ρ,α,hD,hd,hχ,hh,tendsto_atTop_mono hv tendsto_natCast_atTop_atTop,hp,?_,?_⟩
  · intro n
    exact div_le_div_of_nonneg_right (div_le_self zero_le_one
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by norm_num)
  simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)

namespace DriftPeaks
variable (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)

include p

theorem sub {t : ℕ → ℕ} (ht : StrictMono t) :
    DriftPeaks ζ₀ Wn φ ψ m L B J cap (χ ∘ t) D d (v ∘ t) (U ∘ t) (ρ ∘ t) (α ∘ t) :=
  ⟨p.shape.sub t,fun n => p.valid (t n),p.sizes.comp ht.tendsto_atTop,fun n => p.positive (t n),
    fun n => p.small (t n),p.slow.comp ht.tendsto_atTop⟩

theorem occupied : Occupied (supply P) (length v) α (64*ζ₀.val) U (falsePeaks v ρ D d) :=
  ⟨p.sizes,p.slow,fun n => (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [depth_pos ζ₀] : -(64*ζ₀.val) ≤ -(48*ζ₀.val)) (v n).p.i.length_pos.le)).trans
      (p.valid n).large,fun n => (p.valid n).joint⟩

theorem shrinks (n : ℕ) : Shrink Wn (χ n) (v n) (U n) (2*α n) := by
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
  vary_shrink_deep p.shape (fun n => (p.valid n).observed.1.origin)
    (show Tendsto (fun n => 2*α n) atTop (𝓝 0) by simpa using p.slow.const_mul 2)
    p.shrinks

end DriftPeaks

theorem DriftPeaks.silent (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ) (i : ℕ) :
    OffBall.Small (supply P) U (falsePeaks v ρ D d) (fun n => alert (v n) i) := by
  have ha := shrink_pos q
  have hb := aperture_pos hk
  refine p.occupied.relative (half_pos (lt_min hk (by norm_num : (0:ℝ) < 16))) ?_
  filter_upwards [p.deep.eventually (eventually_gt_atTop i),hq,p.sizes.eventually (alert_budget (ζ₀:=ζ₀) hk),
    p.slow.eventually (gt_mem_nhds (show 0 < aperture κ*(shrink q*shrink q^i) by positivity))]
    with n hi hh hN hn
  obtain ⟨x,hx⟩ := (p.valid n).reads
  refine (alert_price (v n) (p.valid n).observed.1.origin.regular hi hh
    (hx.mono ?_)).trans (hN _ (p.valid n).large)
  refine (mul_le_mul_of_nonneg_right hn.le (v n).radius_pos.le).trans ?_
  rw [mul_assoc,mul_comm (shrink q*shrink q^i)]
  exact mul_le_mul_of_nonneg_left ((v n).cellRadii hi).1 hb.le


namespace DriftPeaks
variable (p : DriftPeaks ζ₀ Wn φ ψ m L B J cap χ D d v U ρ α)
    {X : ℕ → Space Ω → ℕ → ℝ} {bad : ℕ → ℕ → Set (Space Ω)}
include p

theorem select (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ)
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

theorem clean (hk : 0 < κ) (hq : ∀ᶠ n in atTop, QuietMasks ζ₀ Wn (χ n) (v n).p (v n).j κ)
    (a : Reference v) (hc : SegmentClipping Wn φ ψ (64*ζ₀.val) B) (hp : m.Profiles)
    (hx : Exterior (supply P) (length v) (64*ζ₀.val) U X) (F : ℕ → EuclideanRealL2)
    (hb : ∀ k, Cheap (supply P) (length v) (64*ζ₀.val) (bad k)) :
    ∃ (t : ℕ → ℕ) (ω : ℕ → Space Ω), Along F X bad t ω 0 ∧
      VaryFocus (fun n => (p.valid n).observed.1.origin) t ω ∧
      Silent (v ∘ t) ω ∧ ∀ n, ω n ∈ falsePeaks v ρ D d (t n) := by
  have hr n := (p.valid n).observed.1.origin
  obtain ⟨K,hK,y,hy⟩ := vary_few Wn φ ψ p.shape hp p.sizes hr (fun n => (p.valid n).observed.2.1) ((64*ζ₀.val)+1)
  let f (u : ℕ × ℕ) := if u.1 = 0 then bad u.2 else if u.1 = 1 then
    fun n => changed (χ n) (Seed.copy Wn 0) B (v n).p.i else y.bad u.2
  have hh (j : ℕ) : Cheap (supply P) (length v) (64*ζ₀.val) (f (Nat.unpair j)) := by
    unfold f
    split
    · exact hb _
    split
    · exact hc.cheap p.shape p.sizes a hr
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

end DriftPeaks

end Critical.Shield.Spatial.Deep
end
