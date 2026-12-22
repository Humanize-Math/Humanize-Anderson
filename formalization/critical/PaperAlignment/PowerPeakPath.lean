import PaperAlignment.PowerPeakFlash
import Critical.AnnulusBallTimed
import FixedMass.Talenti

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

theorem cold_limit (a : MovingSlots v ρ Y τ) (h : FlatLimit r)
    (ht : TalentiSharpSobolev4) (h₀ : Sparse Wn v z)
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hx : NearSite v X) (hx' : NearSite v X') :
    Tendsto (fun n => (Y n).S^3 *
      ‖physicalHeatSmoothedKernel (ratioCold (Y n)) ((Y n).field (z n)) (X n,X' n)‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period h₀.large (fun n => (hr n).high)
  let s := r.testing hp hj 0 (le_refl (0:ℝ))
  obtain ⟨ξ,hh⟩ := hx
  obtain ⟨ξ',hh'⟩ := hx'
  obtain ⟨l,hl,hl'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh
  obtain ⟨p,hp',hk'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh'
  have ha := cold_load a hp l hl hl'
  have hb := cold_solution a ht h s hr p hp' hk'
  rw [← h.heat ht (angle_pos a.positive) p] at hk'
  have hc := ha.tracks hr hp hb hk'
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg (Y n).positive.le _) (norm_nonneg _))
    (fun n => raw_bound _ _ (a.upper n) _ _) ?_
  simpa only [norm_zero] using hc.norm

theorem no_counterexample (ht : TalentiSharpSobolev4) (hD : 0 < D) (hd : 0 < d) :
    ¬Counterexample Wn φ m L B D d := by
  rintro ⟨v,z,r,ρ,h₀,hg,hj,h,hh⟩
  obtain ⟨l,τ,Y,X,X',hl,ha,hx,hx',hd'⟩ := high_slots hg hD hh
  have hr n : (v (l n)).p.Origin Wn φ (L+1) B := (v (l n)).allowed
  have hh' : FlatLimit (r.sub hl) := h
  have hp := cold_limit ha hh' ht (h₀.sub hl) hr (hj.comp hl.tendsto_atTop) hx hx'
  exact (not_le.mpr hd) (ge_of_tendsto hp (.of_forall fun n => (hd' n).le))


end Critical.Shield.Spatial.PulsePeak
end

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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
open Point.High
open Deep (Depth depth_pos)
variable {ζ₀ : Depth}

structure Challenge (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (D d κ : ℝ) (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (E : Set (Space Ω)) (s : ℝ) : Prop where
  observed : ObservedRecord Wn φ q m L B J rates v.p v.j
  positive : 0 < s
  lower : s ≤ v.radius
  upper : v.radius ≤ 2*s
  reads : Shielded Wn φ v E κ
  large : Real.exp (-(48*ζ₀.val)*v.p.i.length) ≤ (supply P).real E
  joint : Real.exp (-κ*v.p.i.length)*(supply P).real E ≤
    (supply P).real (E ∩ flash v s (D+2) d)

structure RunPeaks (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (D d : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (U : ℕ → Set (Space Ω)) (ρ α : ℕ → ℝ) : Prop where
  valid : ∀ n, Challenge ζ₀ Wn φ m L B J rates D d (α n) (v n) (U n) (ρ n)
  sizes : Tendsto (length v) atTop atTop
  positive : ∀ n, 0 < α n
  small : ∀ n, α n ≤ 1/2
  slow : Tendsto α atTop (𝓝 0)

theorem run_peaks
    (h : ¬∃ κ > 0, ∃ T : ℝ, ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
      (E : Set (Space Ω)) (s : ℝ), T ≤ v.p.i.length → ¬Challenge ζ₀ Wn φ m L B J rates D d κ v E s) :
    ∃ v U ρ α, RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α := by
  let α (n : ℕ) := 1/((n:ℝ)+1)/2
  have hp (n) : 0 < α n := by unfold α; positivity
  push_neg at h
  choose v U ρ hv hh using fun n : ℕ => h (α n) (hp n) n
  refine ⟨v,U,ρ,α,hh,tendsto_atTop_mono hv tendsto_natCast_atTop_atTop,hp,?_,?_⟩
  · intro n
    exact div_le_div_of_nonneg_right (div_le_self zero_le_one
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by norm_num)
  simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)

namespace RunPeaks
variable (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)

include p

theorem sub {t : ℕ → ℕ} (ht : StrictMono t) :
    RunPeaks ζ₀ Wn φ m L B J rates D d (v ∘ t) (U ∘ t) (ρ ∘ t) (α ∘ t) :=
  ⟨fun n => p.valid (t n),p.sizes.comp ht.tendsto_atTop,fun n => p.positive (t n),
    fun n => p.small (t n),p.slow.comp ht.tendsto_atTop⟩

theorem occupied : Occupied (supply P) (length v) α (64*ζ₀.val) U (falsePeaks v ρ D d) :=
  ⟨p.sizes,p.slow,fun n => (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [depth_pos ζ₀] : -(64*ζ₀.val) ≤ -(48*ζ₀.val)) (v n).p.i.length_pos.le)).trans
      (p.valid n).large,fun n => (p.valid n).joint⟩


theorem shrinks (n : ℕ) : Shielded Wn φ (v n) (U n) (α n) := (p.valid n).reads

theorem deep : Tendsto (fun n => (v n).j) atTop atTop :=
  shield_deep (fun n => (p.valid n).observed.1.origin) p.slow p.shrinks
end RunPeaks



def Eligible (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (M κ : ℝ) : Prop :=
  ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)) (E : Set (Space Ω)),
    v.p.i.length = M → ObservedRecord Wn φ q m L B J rates v.p v.j →
      ¬ShieldTrial Wn φ v E κ κ (64*ζ₀.val)

omit [HeatRatio] in
theorem prior_cost {u : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
    (hr : ObservedRecord Wn φ q m L B J rates u.p u.j)
    (hi : i < u.j) (h : Eligible ζ₀ Wn φ m L B J rates u.p.i.length κ)
    (hs : Shielded Wn φ u E γ) (hk : 0 < κ)
    (hγ : γ*u.radius ≤ κ*u.cellRadius i)
    (hE : Real.exp (-(48*ζ₀.val)*u.p.i.length) ≤ (supply P).real E)
    (k : Fin (u.p.r.tiles (u.prev i)).n) :
    (supply P).real ((u.p.site (u.prev i) k).relaxed ∩ E) ≤
      Real.exp (-κ*u.p.i.length)*(supply P).real E + Real.exp (-(64*ζ₀.val)*u.p.i.length) := by
  have hh := u.prev_lt hi
  let v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B) :=
    ⟨u.p,hr.1.origin,u.prev i,hh.trans u.inside,k,fun l hl => (hr.2.1 l (hl.trans hh)).safe⟩
  have ho : ObservedRecord Wn φ q m L B J rates v.p v.j :=
    ⟨hr.1,fun j hj => hr.2.1 j (hj.trans hh),fun j hj => hr.2.2 j (hj.trans (Nat.succ_lt_succ hh))⟩
  have hv : Shielded Wn φ v E κ := by
    obtain ⟨y,hy,h₀,he⟩ := hs
    exact ⟨y,hk,h₀.trans hγ,fun l hl r h₁ => he l (hl.trans hh.le) r (hγ.trans h₁)⟩
  refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [inter_comm]
  exact le_of_not_ge fun hg => h v E rfl ho
    ⟨ho.2.1,hv,(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [depth_pos ζ₀] : -(64*ζ₀.val) ≤ -(48*ζ₀.val))
      u.p.i.length_pos.le)).trans hE,hg⟩

omit [HeatRatio] in
theorem alert_price (u : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (hr : ObservedRecord Wn φ q m L B J rates u.p u.j)
    (hi : i < u.j) (h : Eligible ζ₀ Wn φ m L B J rates u.p.i.length κ)
    (hs : Shielded Wn φ u E γ) (hk : 0 < κ)
    (hγ : γ*u.radius ≤ κ*u.cellRadius i)
    (hE : Real.exp (-(48*ζ₀.val)*u.p.i.length) ≤ (supply P).real E) :
    (supply P).real (E ∩ alert u i) ≤
      3^4*u.p.i.length^4*(Real.exp (-κ*u.p.i.length)*(supply P).real E +
        Real.exp (-(64*ζ₀.val)*u.p.i.length)) := by
  have hh := u.prev_lt hi
  rw [inter_comm,alert]
  have hu : (⋃ k ∈ u.nearby 1 (u.prev i), (u.p.site (u.prev i) k).relaxed) ∩ E ⊆
      ⋃ k ∈ u.nearby 1 (u.prev i), ((u.p.site (u.prev i) k).relaxed ∩ E) := by
    intro z hz
    obtain ⟨k,hk,hz'⟩ := Set.mem_iUnion₂.mp hz.1
    exact Set.mem_iUnion₂.mpr ⟨k,hk,hz',hz.2⟩
  refine (measureReal_mono hu).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun k _ => prior_cost hr hi h hs hk hγ hE k)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (u.nearby_size hr.1.origin.regular 1 _ hh) (by positivity)




theorem RunPeaks.silent (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ) (i : ℕ) :
    OffBall.Small (supply P) U (falsePeaks v ρ D d) (fun n => alert (v n) i) := by
  have ha := shrink_pos q
  have hb := hk
  refine p.occupied.relative (half_pos (lt_min hk (by norm_num : (0:ℝ) < 16))) ?_
  filter_upwards [p.deep.eventually (eventually_gt_atTop i),hq,p.sizes.eventually (Deep.alert_budget (ζ₀:=ζ₀) hk),
    p.slow.eventually (gt_mem_nhds (show 0 < κ*(shrink q*shrink q^i) by positivity))]
    with n hi hh hN hn
  refine (alert_price (v n) (p.valid n).observed hi hh (p.shrinks n) hk ?_
    (p.valid n).large).trans (hN _ (p.valid n).large)
  refine (mul_le_mul_of_nonneg_right hn.le (v n).radius_pos.le).trans ?_
  rw [mul_assoc,mul_comm (shrink q*shrink q^i)]
  exact mul_le_mul_of_nonneg_left ((v n).cellRadii hi).1 hk.le




open scoped ENNReal
namespace RunPeaks
variable (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    {X : ℕ → Space Ω → ℕ → ℝ} {bad : ℕ → ℕ → Set (Space Ω)}
include p

theorem select (hk : 0 < κ) (hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ)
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

theorem clean (hk : 0 < κ) (hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ)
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




theorem RunPeaks.counterexample (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ)
    (a : Reference v) (hc : Clipping Wn φ (64*ζ₀.val) B) (hp : m.Profiles)
    (s : Alarm.Schedule v) {X : ℕ → Space Ω → ℕ → ℝ}
    (hx : Exterior (supply P) (length v) (64*ζ₀.val) U X)
    (hd : Changes v (ticket (64*ζ₀.val)) s.a s.pos X) : Counterexample Wn φ m L B D d := by
  obtain ⟨cf,hcf⟩ := hd.faults
  obtain ⟨t,z,halong,hfocus,hsilent,hflash⟩ := p.clean hk hq a hc hp hx s.target (cheap_ticket cf)
  have he (n) := (p.valid n).observed.1.origin
  obtain ⟨g,hg,⟨r⟩⟩ := select_series (b := v ∘ t) (fun n => he (t n)) z
  let f := t ∘ g
  have hf : StrictMono f := halong.mono.comp hg
  have ha := sub_along halong hg
  have hsp := (hfocus.sub hg).sparse p.sizes hf
  have hm := a.matrices.sub hf
  have ht := p.deep.comp hf.tendsto_atTop
  have ho n := he (f n)
  have hp := Series.weighted_moved ho ht hm hsp s.pos s.small
    (hcf f (z ∘ g) hf ha.avoid r) (s.matching ha r)
  refine ⟨v ∘ f,z ∘ g,r,ρ ∘ f,hsp,hm,ht,?_,?_⟩
  · intro l k
    exact (hsilent.sub hg).equation ho hsp ht hm (hp 0 l) k
  intro n
  exact ⟨(p.valid (f n)).positive,(p.valid (f n)).lower,(p.valid (f n)).upper,hflash (g n)⟩




theorem RunPeaks.timed (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (hk : 0 < κ) (hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ)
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
  have hκ := p.slow
  have hH : (0:ℝ) ≤ (64*ζ₀.val) := by have := depth_pos ζ₀; positivity
  rcases hi with hi|hi
  · have h₆ := Boot.size_record p.sizes (fun n => (h₀ n).1)
    let s := Flux.early t a hα le_rfl
    refine p.counterexample hk hq r hc hd s
      (shield_raw_exterior hH p.sizes r ho hκ p.shrinks s.left s.right) ?_
    exact Scan.raw_changes hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
      hi t a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho p.sizes hmv hi t s h₁
        hc r (by positivity) h₆)
  let step n := Classical.choice (Visit.after_start (v := v n) (ho n).regular (hi n))
  let s := Flux.late t a hα le_rfl p.sizes
  have ha := h.retained_anchors hb family p.sizes h₀ step
  have hm' : MassData step := ha.mass ho p.sizes r.near (by intro n; rw [r.symbol]; rfl) r.clock
  let y := s.signs step (Faults.empty v M)
  refine p.counterexample hk hq r hc hd s
    (shield_later_exterior y ho hmv p.sizes hm hp hm' hH hκ p.shrinks) ?_
  exact Scan.cut_changes hd hl hb ho p.sizes hmv hz hu e'.rate e'.strength h₅ (ticket (64*ζ₀.val))
    step t a hα h₁ le_rfl h₄

theorem RunPeaks.failure (p : RunPeaks ζ₀ Wn φ m L B J rates D d v U ρ α)
    (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) : Counterexample Wn φ m L B D d := by
  have hH : (0:ℝ) ≤ (64*ζ₀.val) := by have := depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,T,hquiet⟩ := h.shield_forbid hl hb family hH hc hT hh hk hK hk'
  have hq : ∀ᶠ n in atTop, Eligible ζ₀ Wn φ m L B J rates (length v n) κ := by
    filter_upwards [p.sizes.eventually (eventually_ge_atTop T)] with n hn
    intro w E he ho
    exact hquiet w E (hn.trans_eq he.symm) ho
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


theorem forbid (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) (hD : 0 < D) (hd : 0 < d) :
    ∃ κ > 0, ∃ T : ℝ, ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
      (E : Set (Space Ω)) (s : ℝ), T ≤ v.p.i.length → ¬Challenge ζ₀ Wn φ m L B J rates D d κ v E s := by
  by_contra hn
  obtain ⟨v,U,ρ,α,p⟩ := run_peaks hn
  have hT := FixedMass.talenti_sharp_sobolev_four
  exact no_counterexample hT hD hd (p.failure h hl hb family hc hT hh hk hK hk')

end Critical.Shield.Spatial.PulsePeak
end
