import PaperAlignment.PowerLensGlobal
import PaperAlignment.EarlierFaceLimits
import PaperAlignment.EarlierFaceRows
/-! Passage to the post-insertion limit without changing the observation heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open Filter Set Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance iEarlierBriefTimeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2700000
set_option Elab.async false
set_option maxRecDepth 3400
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "State" => Trajectory.Body
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
variable {ι : Type} {L : Filter ι}

open private face_apply_time from PaperAlignment.EarlierFaceTime
theorem brief_report_time {σ : ℝ} (hσ : 0 < σ) (b : ι → Contact Z δ) (fa : ∀ i, (b i).a = a.a)
    (fb : ∀ i, (b i).b = a.b) (ht : Tendsto (fun i => (b i).s) L (𝓝 a.s))
    (z : Z) (v : State) (D : Op) (p : UnitTorus × UnitTorus) :
    Tendsto (fun i => Reading.shortReport (b i).positive hσ (sandwich (b i) z v D) p) L
      (𝓝 (Reading.shortReport a.positive hσ (sandwich a z v D) p)) := by
  let T i := (b i).a.L (b i).s - a.a.L a.s
  have ht₀ : Tendsto (fun i => (b i).S) L (𝓝 a.S) := by
    simpa only [Contact.S, RealAxis.HeatSymbol.time] using ht.neg.rexp.pow 2
  have ht₁ : Tendsto T L (𝓝 0) := by
    have hu := (Lens.FixedTrack.L_cont a.a).continuousAt.tendsto.comp ht
    simpa only [T,fa,Function.comp_def,sub_self] using hu.sub
      (tendsto_const_nhds (x:=a.a.L a.s))
  have he := fun i => face_time_step a (b i) (fa i) (fb i) z v D
  have hz : Tendsto (fun i => ‖T i * a.G z‖) L (𝓝 0) := by
    simpa only [zero_mul,norm_zero] using (ht₁.mul (tendsto_const_nhds (x:=a.G z))).norm
  have hg : Tendsto (fun i => (b i).G z) L (𝓝 (a.G z)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hp : Tendsto (fun i => ((b i).S/δ)*‖T i * a.G z‖) L (𝓝 0) := by
      simpa only [mul_zero] using (ht₀.div_const δ).mul hz
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) hp
    rw [(he i).1,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((b i).solve z).choose_spec.2
      (norm_nonneg _))
  have hm : Tendsto (fun i => markedLeg (b i) z v D) L (𝓝 (markedLeg a z v D)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hp : Tendsto (fun i => earlierLegFee (b i) z v D) L (𝓝 (earlierLegFee a z v D)) := by
      simp only [earlierLegFee,fb]
      exact (((tendsto_const_nhds.mul (((tendsto_const_nhds.add
        (tendsto_const_nhds.mul ht₀)).add tendsto_const_nhds))).mul tendsto_const_nhds).add
          (ht₀.mul tendsto_const_nhds)).div_const _
    have hp' : Tendsto (fun i => earlierLegFee (b i) z v D * ‖T i * a.G z‖) L (𝓝 0) := by
      simpa only [mul_zero] using hp.mul hz
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun i => ?_) hp'
    rw [(he i).2,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (earlier_marked_norm _ _ _ _)
      (norm_nonneg _))
  have hb : Tendsto (fun i => (b i).base) L (𝓝 a.base) := by
    simp only [Contact.base,cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]
    exact tendsto_const_nhds.sub ht₀.neg.rexp
  have hc : Tendsto (fun i => sandwich (b i) z v D) L (𝓝 (sandwich a z v D)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hb.pow 2).inv₀ (pow_ne_zero _ a.base_pos.ne')).neg).smul (hg.mul hm)
  have hp := face_pulse_time (fun i => mul_pos hσ (b i).positive)
    (mul_pos hσ a.positive) (ht₀.const_mul σ)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht₀.pow 3)).mul
    ((hp p.1).inner (face_apply_time hc (hp p.2)))
end Critical.Shield.Method.Vary.Gauge.Shot
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefBothUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} {σ : ℝ} (hσ : 0 < σ) (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


/-- At a micro face use the same coefficient cut-off on the left and on the right. -/
def briefFaceEntry (hi : i ≤ endIndex) (X : TangentV) (hj : j < s.grid.k) (p : PT) (z : ℕ → Ω) :=
  d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p z -
    d.shortRowEntry hσ hi X hj.le (s.grid.arc_right j) p z

variable {D : Set (ℕ → Ω)} {a b F : ℝ} {p : PT}
theorem brief_apply {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hh : s.grid.firstFace t = j) (hi : i ≤ endIndex)
    (hp : ∀ e : s.Shot t, Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X hj ht p)) F := by
  subst j
  exact hp ⟨hj,ht⟩

theorem brief_both (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (hD : MeasurableSet D)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X hj.le (s.grid.arc_right j) p)) F ∧
    Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p)) F := by
  have hl : j+1 < s.grid.k := by
    exact lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  constructor
  · exact d.brief_apply hσ X hj.le (s.grid.arc_right j) (face_first hj (s.grid.log_rise hl) le_rfl)
      hi (hp _ ⟨le_rfl,hu⟩)
  have he : (fz) < s.grid.logPoint (j+1+1) := by
    by_cases h : j+1+1 < s.grid.k
    · exact s.grid.log_rise h
    exact ht.trans_le (s.grid.logPoint_mono (not_lt.mp h))
  obtain ⟨t,_,hs,hc⟩ := exists_seq_strictAnti_tendsto' (lt_min hu he)
  have ht' (n : ℕ) : t n ∈ s.grid.arc (j+1) :=
    ⟨(hs n).1.le,((hs n).2.trans_le (min_le_right _ _)).le⟩
  let V (n : ℕ) := d.shortRowEntry hσ hi X hj (ht' n) p
  let U := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
  have hb (m : ℕ) : Bound ν₀ n (D.indicator (V m)) F :=
    d.brief_apply hσ X hj (ht' m) (face_first hl (hs m).1 (ht' m).2) hi
      (hp (t m) ⟨(hs m).1.le,(hs m).2.trans_le (min_le_left _ _)⟩)
  have hv (z : ℕ → Ω) : Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    brief_report_time ((h₀).contact hj (s.grid.arc_left (j+1))) hσ
      (fun n => (h₀).contact hj (ht' n)) (fun _ => rfl) (fun _ => rfl)
        hc.neg z (forward (r₀) w.2.1.2.1 X).2.1 (d.driver hi X (j+1) z) p
  have hv' (z : ℕ → Ω) : Tendsto (fun n => D.indicator (V n) z) atTop (𝓝 (D.indicator U z)) := by
    by_cases hz : z ∈ D
    · simp only [Set.indicator_of_mem hz]
      exact hv z
    simp only [Set.indicator_of_not_mem hz]
    exact tendsto_const_nhds
  refine ⟨(hb 0).pos,(d.shortRow_measured hσ hi X hj (s.grid.arc_left (j+1)) p).indicator hD,?_⟩
  exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun m => (hb m).measured) _ (.of_forall hv')).trans
    (liminf_le_of_le (h:=fun b' hh => by
      obtain ⟨m,hm⟩ := hh.exists
      exact hm.trans (hb m).upper))

theorem brief_indicator (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (hD : MeasurableSet D) (hn : n ≠ 0)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      Bound ν₀ n (D.indicator (d.shortRowEntry hσ hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.briefFaceEntry hσ hi X hj p)) (F+F) := by
  obtain ⟨h₁,h₂⟩ := d.brief_both hσ X hi hj ht hu hD hp
  have he : D.indicator (d.briefFaceEntry hσ hi X hj p) =
      fun z => D.indicator (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p) z -
        D.indicator (d.shortRowEntry hσ hi X hj.le (s.grid.arc_right j) p) z := by
    funext z
    by_cases hz : z ∈ D <;> simp [hz,briefFaceEntry]
  rw [he]
  exact h₂.sub h₁ hn



open Alarm.OffBall Alarm.Selection
open scoped ProbabilityTheory
variable {r : ℝ}
theorem brief_cond_post (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (U₁ : ℝ)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      let V := d.shortRowEntry hσ hi X e.bound e.arc p
      Bound ν₀ 128 V F ∧ Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U₁ p.1)).space] z) r) :
    let V := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
    Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U₁ p.1)).space] z) (r+r) := by
  have hl : j+1 < s.grid.k := lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  have he : (fz) < s.grid.logPoint (j+1+1) := by
    by_cases h : j+1+1 < s.grid.k
    · exact s.grid.log_rise h
    exact ht.trans_le (s.grid.logPoint_mono (not_lt.mp h))
  obtain ⟨t,_,hs,hc⟩ := exists_seq_strictAnti_tendsto' (lt_min hu he)
  have ht' (n : ℕ) : t n ∈ s.grid.arc (j+1) :=
    ⟨(hs n).1.le,((hs n).2.trans_le (min_le_right _ _)).le⟩
  let V (n : ℕ) := d.shortRowEntry hσ hi X hj (ht' n) p
  let U := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
  have hb (m : ℕ) : Bound ν₀ 128 (V m) F ∧
      Bound ν₀ 128 (fun z => V m z - (ν₀)[V m | (rawInfo W (testing U₁ p.1)).space] z) r := by
    have hh (l : ℕ) (hl : l ≤ s.grid.k) (ht : t m ∈ s.grid.arc l)
        (he : s.grid.firstFace (t m) = l) :
        let W₁ := d.shortRowEntry hσ hi X hl ht p
        Bound ν₀ 128 W₁ F ∧ Bound ν₀ 128 (fun z => W₁ z - (ν₀)[W₁ | (rawInfo W (testing U₁ p.1)).space] z) r := by
      subst l
      exact hp (t m) ⟨(hs m).1.le,(hs m).2.trans_le (min_le_left _ _)⟩ ⟨hl,ht⟩
    exact hh _ hj (ht' m) (face_first hl (hs m).1 (ht' m).2)
  have hv (z : ℕ → Ω) : Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    brief_report_time ((h₀).contact hj (s.grid.arc_left (j+1))) hσ
      (fun n => (h₀).contact hj (ht' n)) (fun _ => rfl) (fun _ => rfl)
        hc.neg z (forward (r₀) w.2.1.2.1 X).2.1 (d.driver hi X (j+1) z) p
  have hx : Bound ν₀ 128 U F := by
    refine ⟨(hb 0).1.pos,d.shortRow_measured hσ hi X hj (s.grid.arc_left (j+1)) p,?_⟩
    exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun j => (hb j).1.measured) _ (.of_forall hv)).trans
      (liminf_le_of_le (h:=fun b' hh => by
        obtain ⟨j,hj⟩ := hh.exists
        exact hj.trans (hb j).1.upper))
  exact face_cond_limit (rawInfo W (testing U₁ p.1)).le (by decide) hv hx (fun n => (hb n).1) (fun n => (hb n).2)



end Board
end Gauge
end Critical.Shield.Method.Vary
end
