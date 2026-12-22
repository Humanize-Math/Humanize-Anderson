import Critical.ScoreNoiseMatch

/-!
# Inverse change of variables on the physical tape

At fixed observed coordinates the inverse map subtracts the smoothed
decision, then restores the original scale of each auxiliary field.
This tape has its original joint law even on the exceptional event.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Seed TopologicalSpace
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 690000

variable {T : Type} [MeasurableSpace T] {P : ProbabilityMeasure T}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

namespace Protocol
variable {n : ℕ} {R : ℝ} (p : Protocol ℕ n R)

theorem displaced_second (l : ℕ) (z : Space T) : (p.displaced W l z).2 = z.2 := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih

theorem displaced_prefix (k l : ℕ) (h : k ≤ l) (z : Space T) :
    sliceCode (p.displaced W l z).1 k h = (p.displaced W k z).1 := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ l ih =>
    by_cases h₁ : k = l+1
    · subst k
      rfl
    have h₂ : k ≤ l := by omega
    funext i
    change (p.displaced W (l+1) z).1 (i.castLE h₂).castSucc = _
    rw [displaced]
    simp only [append,Fin.snoc_castSucc]
    exact congrFun (ih h₂) i

end Protocol

namespace Replay
variable {β N τ : ℝ} {s : Setup β} {q : Parameters} {r : Mesh s N τ} {m : Method s}
  {j : ℕ} (b : Replay q m r j)

def unscale (q : Parameters) (t : ℝ) : C(ℝ,ℂ) :=
  ⟨fun x => ((q.N/t*x : ℝ):ℂ),Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)⟩

def undo (z : State ℕ (j+1)) : Tape j :=
  Fin.cases (b.field z.2) (fun k : Fin (j+1) =>
    (unscale q (r.t (k+1))).comp (b.residue k k.isLt z))

theorem measurable_undo : Measurable b.undo := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.cases with
  | zero =>
    change Measurable (fun z : State ℕ (j+1) => b.field z.2)
    exact measurable_const.add
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  | succ k =>
    simp only [undo,Fin.cases_succ]
    exact (ContinuousMap.continuous_postcomp (X := UnitTorus) _).measurable.comp
      (b.measurable_residue k k.isLt)

theorem matches_undo (z : State ℕ (j+1)) : b.Matches z (b.undo z) := by
  refine ⟨rfl,fun k hk => ?_⟩
  have he : channel j k = (⟨k,hk⟩ : Fin (j+1)).succ := by
    apply Fin.ext
    exact min_eq_left (by omega)
  ext y
  simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,he,undo,
    Fin.cases_succ,unscale,Complex.ofReal_re,Real.sq_sqrt (r.pos (k+1)).le]
  have hn := q.pos.ne'
  have ht := (r.pos (k+1)).ne'
  field_simp
  ring

def tape (z : Space T) : Tape j :=
  Fin.cases (b.field z.2) (fun k : Fin (j+1) =>
    m.d.φ.sample W (Real.sqrt (r.t (k+1))) (z.1 k))

theorem measurable_tape : Measurable (b.tape W) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.cases with
  | zero =>
    change Measurable (fun z : Space T => b.field z.2)
    exact measurable_const.add
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  | succ k =>
    simp only [tape,Fin.cases_succ]
    exact (m.d.φ.measurable_sample W _).comp ((measurable_pi_apply k.val).comp measurable_fst)

theorem residue_ae (v : ℝ≥0) (k : ℕ) (hk : k < j+1) :
    ∀ᵐ z ∂Protocol.base P v, b.residue k hk (b.program.protocol.displaced W (j+1) z) =
      b.program.noise W k hk z := by
  filter_upwards [b.program.read_ae W rfl v k hk] with z hz
  let d := b.program.protocol
  have he : pastCode (d.displaced W (j+1) z) k hk = d.displaced W k z := by
    exact Prod.ext (d.displaced_prefix W k (j+1) hk.le z)
      ((d.displaced_second W (j+1) z).trans (d.displaced_second W k z).symm)
  have hi : (d.displaced W (j+1) z).1 ⟨k,hk⟩ =
      (d.displaced W (k+1) z).1 (Fin.last k) :=
    congrFun (d.displaced_prefix W (k+1) (j+1) hk z) (Fin.last k)
  change decoded q (r.t (k+1)) ((d.displaced W (j+1) z).1 ⟨k,hk⟩) -
    b.predict k hk (d.displaced W (j+1) z) = _
  have ha : b.predict k hk (d.displaced W (j+1) z) = b.program.smoothed W k hk z := by
    simp only [predict,he]
    rfl
  rw [hi,ha]
  change b.program.read k hk (b.program.protocol.displaced W (k+1) z).1 - _ = _
  rw [hz,add_sub_cancel_left]

theorem undo_ae (v : ℝ≥0) :
    (b.undo ∘ b.program.protocol.displaced W (j+1)) =ᵐ[Protocol.base P v] b.tape W := by
  filter_upwards [ae_all_iff.mpr (fun k : Fin (j+1) => b.residue_ae W v k k.isLt)] with z hz
  funext i
  induction i using Fin.cases with
  | zero =>
    change b.field (b.program.protocol.displaced W (j+1) z).2 = b.field z.2
    rw [Protocol.displaced_second]
  | succ k =>
    simp only [Function.comp_apply,undo,Fin.cases_succ,tape,hz k]
    ext y
    change (((q.N/r.t (k+1))*(q.N⁻¹*r.t (k+1)*
      (m.d.φ.sample W (Real.sqrt (r.t (k+1))) (z.1 k) y).re) : ℝ):ℂ) =
        m.d.φ.sample W (Real.sqrt (r.t (k+1))) (z.1 k) y
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have hn := q.pos.ne'
      have ht := (r.pos (k+1)).ne'
      field_simp
      ring
    · rw [Complex.ofReal_im,m.d.φ.sample_real]

def readTape := b.undo ∘ b.program.protocol.fixed W (j+1)

theorem measurable_readTape : Measurable (b.readTape W) :=
  b.measurable_undo.comp ((b.program.protocol.fixed_measurable W (j+1)).mono
    ((history T).le _) le_rfl)

theorem readTape_law {v : ℝ≥0} (hv : v ≠ 0) :
    ((b.program.protocol.line W).run W hv).ν.map (b.readTape W) =
      (Protocol.base P v).map (b.tape W) := by
  have hm := (b.program.protocol.fixed_measurable W (j+1)).mono ((history T).le _) le_rfl
  have hd := (b.program.protocol.displaced_measurable W le_rfl).mono ((history T).le _) le_rfl
  rw [readTape,← Measure.map_map b.measurable_undo hm,← b.program.change_law W hv,
    Measure.map_map b.measurable_undo hd,Measure.map_congr (b.undo_ae W v)]

end Replay
end Critical.ScoreNoise
