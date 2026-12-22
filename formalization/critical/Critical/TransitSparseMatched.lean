import Critical.TransitSparseDelay
import Critical.TransitHeatSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMatchedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Spatial RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {i j : ℕ} {u r t : ℝ}


variable {y : ℝ} (p : s.Shot y)

private theorem match_mask {t u n n' : ℝ} (ht : 0 < t) (hu : 0 < u)
    {a a' : RealAxis.HeatSymbol} {b b' : Modes.Sample (Space Ω)}
    (he : t = u) (hf : n = n') (hb : b = b') (ha : a = a') :
    Sync.decision W m a j ht n b = Sync.decision W m a' j hu n' b' := by
  subst u n' b' a'
  rfl

theorem indexed_length : h.indexed.i.length = A := record_length _ _

include p in
theorem earlier_shot (hx : -A/100 ≤ y) : s.Shot (y-Real.log 2) := by
  have hl : s.grid.logPoint 0 ≤ -A := by
    have hh := s.start 0
    have hb := Real.log_le_log s.startTime_pos (micro_top hh.hl hh.hb le_rfl s.pos.le hh.low)
    rw [Real.log_exp] at hb
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start,Real.sqrt_eq_rpow,Real.log_rpow s.startTime_pos]
    linarith only [hb]
  have h₀ : s.grid.logPoint 0 ≤ y-Real.log 2 := by
    linarith only [hl,hx,s.large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := (sub_le_self y (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    (p.arc.2.trans (s.grid.log_terminal _))
  obtain ⟨hl,hr⟩ := s.grid.first_spec h₀ h₁
  exact ⟨hl,hr⟩

include p h in
theorem earlier_high (hu : β ≤ 1/100000000) : y-Real.log 2 < -β*(-w.1) := by
  have hy : y ≤ -β*A := by
    have he := (face_times (a:=h.indexed) (t:=y) (j:=s.grid.firstFace y) ⟨p.bound,p.arc⟩).2.2
    exact Real.exp_le_exp.mp he
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have he := mul_le_mul_of_nonneg_left h.hi q.beta.le
  norm_num at hl
  linarith only [hl,hu,hy,he]

include h p in
theorem delayed (g : Gauge W φ m B (-w.1)) (hA : A ≤ -w.1)
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) (hx : -A/100 ≤ y) (hu : β ≤ 1/100000000) :
    let a := g.sample w.2.1
    let j := s.grid.firstFace (y-Real.log 2)
    Delayed W h.indexed a (s.grid.firstFace y) j y ∧
      Face a (y-Real.log 2) j := by
  intro a j
  have hs : Sync (s.fixedCourse h.pos w.2.1) a := by
    rw [s.fixed_rolling hA]
    exact s.rolling_sync g w.2.1 hA hf
  have ht := earlier_shot p hx
  have h₀ := (s.grid.logPoint_mono (Nat.zero_le _)).trans ht.arc.1
  have h₁ : y-Real.log 2 ≤ a.r.logPoint a.r.k := by
    rw [final_radius]
    exact (h.earlier_high p hu).le
  obtain ⟨he,hg⟩ := s.grid.first_match a.r hs.start h₀
    (ht.arc.2.trans (s.grid.log_terminal _)) h₁
  have ha : a.r.logPoint 0 ≤ y-Real.log 2 := by
    have hc : s.startTime = a.τ := hs.start
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start] at h₀
    change Real.log (Real.sqrt s.startTime) ≤ _ at h₀
    rw [hc] at h₀
    rwa [Mesh.logPoint,Nat.zero_min,a.r.start]
  obtain ⟨hb,hf'⟩ := a.r.first_spec ha h₁
  have hp : j ≤ s.grid.firstFace y :=
    s.grid.first_le ((sub_le_self y (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans p.arc.2)
  refine ⟨⟨p.bound,hp,hs.start,hs.symbol,hg,
    fun i hi => hs.phase i (fun l hl => hg l (hl.trans hi)),?_,?_⟩,?_⟩
  · intro l hl
    have hn : ticks h.indexed = ticks a := by
      rw [h.indexed_ticks,ticks,g.at_length,hf]
    exact match_mask (m:=m) (W:=W) (j:=l) (s.grid.pos _) (a.r.pos _) (hg _ hl)
      hn (hs.phase l (fun i hi => hg _ (hi.trans hl.le))) hs.symbol
  · intro hj
    have hv := s.grid.logPoint_time (j+1)
    rw [min_eq_left (hj.trans_le p.bound),time,neg_neg,← Real.exp_nat_mul] at hv
    refine le_trans ?_ hv.le
    norm_num
    exact sub_le_iff_le_add.mp ht.arc.2
  · change Face a (y-Real.log 2) (s.grid.firstFace (y-Real.log 2))
    rw [he]
    exact ⟨hb,hf'⟩

end Gauge.Room
end Critical.Shield.Method.Vary
