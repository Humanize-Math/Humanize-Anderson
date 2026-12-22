import PaperAlignment.PowerLensSlideJump
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidePost : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {x : UnitTorus} {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


variable [HeatRatio]
open Alarm.OffBall.Source
variable {K₀ H τ c : ℝ} {a v : ℕ}


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory
variable {o : ℕ} {y : ℝ} {e : s.Shot y}

theorem sliding_gate_measured {y : ℝ} {S : Set (ℕ → Ω)}
    (hS : d.SlidingGate y S) : MeasurableSet S := by
  rcases hS with ⟨j,hj,ht,p,rfl⟩ | ⟨j,hj,hj',i,rfl⟩
  · exact measurableSet_lt measurable_const (entry_measRatio _ _ _)
  · exact m.readMask_meas W φ (h₀).data.i s.grid B (h₀).data.c (h₀).data.kinetic (h₀).symbol
      s.rolling_good.2.1.1 j i

def SlidingSuppression (d : Board s w N θ M) (y : ℝ)
    (V : (ℕ → Ω) → ℂ) (Q : ℝ) (v o : ℕ) :=
  ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    (∀ l ∈ I, d.SlidingGate y (T l)) →
    Bound ν₀ 128 ((⋃ l ∈ I, T l).indicator V) ((A^v)⁻¹*Q)

def SlidingFront (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (k a v o : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.shortRowEntry hσ hi X e.bound e.arc p
  let Q := d.mildFullMajor hσ X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*u))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 U] z) S) ∧
  d.SlidingSuppression y V Q v o

def SlidingPost (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (hj : j < s.grid.k) (k a v o : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
  let Q := d.mildFullMajor hσ X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*(u/2)))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp (fz) ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+2*motionWindow M N θ)*Real.exp (fz) ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (j+1) p.1 U] z) (S+S)) ∧
  d.SlidingSuppression (fz) V (2*Q) v o ∧
  Bound ν₀ 128 (d.briefFaceEntry hσ hi X hj p) ((A^v)⁻¹*Q)

theorem sliding_front (hk : k < endIndex)
    (hy : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hi₁ : k ≤ i) (hi₂ : i ≤ k+1) (hi : i ≤ endIndex) (p : PT)
    (h : d.SlidingInputs hσ uσ X k a v o H K₀ τ) :
    d.SlidingFront hσ hi X e k a v o H K₀ τ p := by
  obtain ⟨hl,hr,ht⟩ := h.estimates y hy hu e
  have hm := h.major
  have hreg := h.regular
  obtain ⟨hb,_⟩ := hr hi₁ hi₂ hi p
  have ha := s.pos
  refine ⟨hb.mono (mul_le_mul_of_nonneg_left hm (by positivity)),?_,?_⟩
  · intro u h₀' S
    obtain ⟨h₁,h₂⟩ := d.projection_mild_rows (e:=e) hσ hk hreg hy hl hi₁ hi₂ hi p u h₀'
    have h₃ : A^a*(Real.exp (-(τ*u))*d.paperMajor X H k)+Real.exp (-(K₀+2)*A)*H ≤ S :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
        (pow_nonneg ha.le a)) le_rfl
    exact ⟨fun hd => (h₁ hd).mono h₃,fun U hU => (h₂ U hU).mono h₃⟩
  intro ι I S hI he
  have hA : 1 ≤ A := by linarith only [h.large,d.fit.low]
  have hI₀ := hI.trans (pow_le_pow_right₀ hA (le_max_left o 12))
  have hbound := ht p I S hI₀ he hi₁ hi₂ hi
  rw [one_mul] at hbound
  refine hbound.mono (mul_le_mul_of_nonneg_right ?_ ((mul_nonneg (Real.exp_pos _).le h.initial).trans
    (h.floor.trans h.major)))
  rw [←one_div, ←one_div]
  exact one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_right₀ hA (Nat.le_succ v))
  
theorem sliding_post (hk : k < endIndex)
    (hi₁ : k ≤ i) (hi₂ : i ≤ k+1) (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : rad k ≤ Real.exp (fz)) (hu : Real.exp (fz) < rad (k+1)) (p : PT)
    (h : d.SlidingInputs hσ uσ X k a v o H K₀ τ) :
    d.SlidingPost hσ hi X hj k a v o H K₀ τ p := by
  have he := (Real.lt_log_iff_exp_lt (d.fit.pos hk)).mpr hu
  have ht : (fz) < s.grid.logPoint s.grid.k := (he.trans_le
    (s.scheduled d.fit d.small hk).arc.2).trans_le (s.grid.logPoint_mono (d.restart_level_open hk))
  have hj' : j+1 < s.grid.k := lt_of_not_ge fun hj' => not_le.mpr ht (s.grid.logPoint_mono hj')
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hleft := (s.grid.logPoint_mono (Nat.zero_le _)).trans (ht.le.trans_eq hf.symm)
  have hc' : j+1 ≤ s.grid.firstFace (-β*A) := by
    apply le_of_not_gt
    intro he'
    have h₀' := ((s.grid.first_spec hleft hf.le).2.2).trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Nat.le_of_lt_succ he')))
    exact not_le.mpr ht (hf.ge.trans h₀')
  have hpost := d.mild_face_post_paper hσ X hk hi₁ hi₂ hi hj hl hu h.initial
    (fun t h₁ h₂ e => ⟨(h.estimates t h₁ h₂ e).1,(h.estimates t h₁ h₂ e).2.1⟩) p
  have hp := d.mild_face_full_post hσ X hk h.regular hl hi₂ hi hj p h.major hpost
  have hA : 1 ≤ A := by linarith only [h.large,d.fit.low]
  have hjump := d.slide_jump_128 hσ uσ X hk hi₁ hi₂ hi hj hl hu h.regular h.large h.price h.initial
    h.floor h.major h.scale h.tau h.separation h.green h.inverse h.far (h.guard _ hc') h.account h.higher h.crude
    (fun t h₁ h₂ e => ⟨(h.estimates t h₁ h₂ e).1,by
      intro q ι I T hI hT l h₃ h₄ h₅
      exact (h.estimates t h₁ h₂ e).2.2 q I T
        (hI.trans (pow_le_pow_right₀ hA (le_max_right o 12))) hT h₃ h₄ h₅⟩) p
  refine ⟨hp.1,hp.2.1,?_,hjump⟩
  intro ι I T hI hT
  let S := ⋃ i ∈ I, T i
  have hS : MeasurableSet S := MeasurableSet.biUnion I.countable_toSet fun i hi' =>
    d.sliding_gate_measured (hT i hi')
  have hpre := d.brief_apply hσ X (D:=S) (n:=128) (p:=p) hj.le (s.grid.arc_right j)
    (face_first hj (s.grid.log_rise hj') le_rfl) hi
    (fun e => (d.sliding_front (e:=e) hσ uσ X hk hl hu.le hi₁ hi₂ hi p h).2.2 I T hI hT)
  have hsum := ((hjump.mono_measure (Measure.restrict_le_self (s:=S))).indicator hS).add hpre (by decide)
  have he' : (fun z => S.indicator (d.briefFaceEntry hσ hi X hj p) z +
      S.indicator (d.shortRowEntry hσ hi X hj.le (s.grid.arc_right j) p) z) =
      S.indicator (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz,briefFaceEntry]
  rw [he'] at hsum
  exact hsum.mono (by apply le_of_eq;ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
