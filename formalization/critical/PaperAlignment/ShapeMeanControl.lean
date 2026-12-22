import Critical.MeanClosed
import PaperAlignment.ShapePairTriple
import PaperAlignment.ShapePairRadial
import PaperAlignment.ShapeAlarmBare
import PaperAlignment.ShapeMeanStrict

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


open OffBall.Source.Boot Force.Mean Force.Mean.PairPath
local notation "μ₀" => (law P : Measure (Space Ω))

namespace MeanPath


theorem segment_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) :
    SegmentMass W φ ψ m L B := by
  intro χ scope v J hχ hl ha step hb
  obtain ⟨r⟩ := AdmissibleRecord.shape_reference hl ha
  have d : VaryBareSources W χ (L+1) B step := by
    refine ⟨|J| *(2*Real.pi)^2,?_⟩
    filter_upwards [hl.eventually_ge_atTop 1,hb] with n hn he
    obtain ⟨c,hc,_,hu⟩ := PointCut.starting_size (ha n) hn
    exact ⟨⟨c,hc,hu⟩,he⟩
  exact (d.anchors hχ hm hmv hl r).mass hχ (fun n => (ha n).origin) hl r.near
    (fun n => by rw [r.symbol]; rfl) r.clock

theorem segment_pair_input (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1)
    {C' : ℝ} (hc : 0 ≤ C') :
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ i < a.r.k, ∀ t ∈ a.r.arc i,
      priorSafe a P i → MeanUpTo a P i t K e →
      (∀ l ≤ i, ∀ s ∈ a.r.arc l, s ≤ t → level a P l s ≤ C'/a.i.length) →
        PairInput a P i t D := by
  obtain ⟨A,hA,hstart⟩ := segment_start_prices W φ χ m L J hm hb
  obtain ⟨K,hK,hpair⟩ := segment_uniform_local_pair W φ χ m L hm hmv hb (segment_mass W φ χ m L B hm hmv)
  obtain ⟨M,hM,h₁⟩ := hpair J e he
  obtain ⟨R,_,h₂⟩ := Track.segment_path_prices W φ χ m (L+1) B hm e.strength e.top he e.rate
    (le_refl 2) (by decide) (by decide : 760+2 ≤ 255*(2+1)) coarseCovarianceOrder
  obtain ⟨S,_,h₃⟩ := Track.segment_path_prices W φ χ m (L+1) B hm e.strength e.top he e.rate
    (by decide : 2 ≤ 3) (by decide) (by decide : 1018+2 ≤ 255*(3+1)) tripleOrder
  obtain ⟨D,hD,hw⟩ := Track.segment_window W φ χ m (L+1) B hmv hA
    (by positivity : 0 ≤ K*(2*Real.pi)^2) hc
  refine ⟨max M (max R S),D,lt_max_of_lt_left hM,hD,?_⟩
  have hexp := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [hstart,h₁,h₂,h₃,eventually_ge_atTop (1:ℝ),
    hexp.eventually (eventually_ge_atTop (2*Real.pi))] with N h₀ h₁ h₂ h₃ hn hπ
  intro t₀ ht₀ a ha hr j hj t ht hp hl hbase U hu hmean
  subst N
  let V : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) V :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have hx := full_arc (b := b) le_rfl ht
  have he : courseField a j t = (full b).field j t := track_field (full b) hr.origin le_rfl hx
  have ho : a.r.logPoint 0 = (full b).logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    rfl
  have hm' := hl.mono (le_max_right M (max R S))
  obtain ⟨he₂,he₃⟩ := h₀ ht₀ (b := b) hr rfl
  obtain ⟨hs₂,hi₂⟩ := h₂ ht₀ (full b) hr.origin rfl t hx.1 (MeanUpTo.advance (b := b)
    hr.origin (hm'.mono (le_max_left R S)))
  obtain ⟨hs₃,hi₃⟩ := h₃ ht₀ (full b) hr.origin rfl t hx.1 (MeanUpTo.advance (b := b)
    hr.origin (hm'.mono (le_max_right R S)))
  rw [weight,he,ho]
  refine hw ht₀ (full b) hr.origin hn hπ t hx ⟨he₂,he₃,hs₂,hi₂,hs₃,hi₃⟩ U hu ?_
  intro i hi s hs hst
  have hs' := scan_arc (b := b) hi hs
  have hw : courseField a i s = (full b).field i s := track_field (full b) hr.origin hi hs
  have hload := h₁ ht₀ a rfl hr i (le_trans hi hj.le) s hs'
    (fun l hl => hp l (hl.trans_le hi))
    (restrict (hl.mono (le_max_left M (max R S))) hi hst)
  have hg : 0 < coupling a.i.strength a.i.ε :=
    div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  have hprice := pow_le_pow_left₀ hg.le (corridor_tiny hr.corridor) 2
  rw [mul_pow,← pow_mul,show (256*2:ℕ) = 512 from rfl,tiny_512 a.i.length_pos] at hprice
  rw [← hw]
  refine ⟨hmean i hi s hs' hst,hbase i hi s hs' hst,?_⟩
  exact hload.trans ((mul_le_mul_of_nonneg_left hprice hK.le).trans_eq
    (by rw [← mul_assoc,← div_eq_mul_inv]))

theorem segment_covariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J A : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1) :
    SegmentCovariance W φ χ m L B J A e := by
  obtain ⟨K,D,hK,hD,h⟩ := segment_pair_input W φ χ m L J hm hmv hb he (cap_pos A).le
  refine ⟨K,D,hK,hD,?_⟩
  unfold SegmentDuring
  filter_upwards [h] with N hn
  intro t₀ ht₀ a ha hr j hj t ht hc hp hu
  refine hn ht₀ a ha hr j hj t ht hp hu ?_
  intro l hl s hs hst
  exact cap_bound hr hmv (hl.trans_lt hj) (fun i hi => hp _ (hi.trans_le hl)) hs
    (earlier hc hl hs hst)

theorem segment_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L J κ : ℝ) (r : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) (he : e.z ≤ 1) :
    PointCut.SegmentFirstStep W φ χ m L B J κ r e :=
  segment_first_step W φ χ m L B J κ r hm hmv he (segment_covariance W φ χ m L J _ hm hmv hb he)

theorem segment_peel_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J κ : ℝ, 
      ∃ e : TailRange, SegmentPeelControl W φ χ q m L B J κ (rateAt l) e := by
  obtain ⟨D,_,h⟩ := segment_uniform_pair_step W φ χ m L b.profiles b.moving hb
    (segment_mass W φ χ m L B b.profiles b.moving)
  filter_upwards [eventually_ge_atTop D] with l hD

  intro J κ
  obtain ⟨c,hc,he⟩ := PointCut.segment_complete_from W φ χ m L B J κ (rateAt l)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.segment_small_from W φ χ m L B J κ e b.profiles b.moving hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.segment_control_from (segment_first W φ χ m L J κ _ b.profiles b.moving hb hu)
    hp (h J κ _ e (hD.trans (le_max_right _ _)) hu)
  exact ⟨e,ht⟩

end MeanPath

end Critical.Shield.Method
