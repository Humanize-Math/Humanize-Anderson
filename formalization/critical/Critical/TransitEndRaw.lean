import Critical.TransitEndModel
import Critical.TransitEndHeat
import Critical.TransitEndPair

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {m} {z : Space Ω} {J p k : ℕ} {K : ℝ} {a : Course (Space Ω) m}

theorem TerminalSample.norm (h : TerminalSample a z) :
    ‖a.plainVector z‖ ≤ a.finalTime/(5*q.setup.δ) := by
  obtain ⟨v,hv⟩ := h.inverse
  rw [hv]
  exact (v.R.le_opNorm _).trans (by
    rw [zeroMode_unit,mul_one]
    exact v.inverse_bound (mul_pos (by norm_num) q.setup.pos))

theorem TerminalSample.sparse (F G : ℕ → C(UnitTorus,ℝ))
    (h : TerminalSample (physical W φ m L B N i c x hG hn r) z)
    (hw : Rings.EndWidth q.setup J p K N) (hi : N ≤ i.length) (hk : k < r.k)
    (hf : uncrowded r F (i.length^(packingPower J p+1)) K)
    (hg : uncrowded r G (i.length^(packingPower J p+1)) K)
    (he : (i.length^packingPower J p)^2 * r.t (k+1) ≤ r.t r.k) :
    charge F G k (smoothAt r hn k ((physical W φ m L B N i c x hG hn r).plainVector z)) ≤
      Ladder.leakage N (2*J)/4 * (r.t r.k/(5*q.setup.δ))^2 := by
  obtain ⟨v,hv⟩ := h.inverse
  rw [hv]
  exact Rings.end_sparse i r hn F G hw hi hk hf hg h.layers.some
    (fun {_} ht hu => h.lower ht hu) v he

def EndMaximal (q : Plan β) (C D : ℝ) : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1 → 2*Real.pi*Real.sqrt s ≤ 1 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      b.ref.D = (matrixKinetic G hG).D → Decay.Prepared (b.V ω) (Real.sqrt s) 1 →
      ∀ p : Stage Screen.iso (b.A ω) s (5*q.setup.δ), ∀ {t n H : ℝ} (ht : 0 < t) (hn : 0 < n),
        t/n^2 ≤ 1 → t ≤ s → s ≤ H^2*t → 0 ≤ H →
        fourth (MeanPath.Sync.heat ht hn (p.R zeroMode)) ≤ (s^2*((D*n^4+25^4*(H^4*C))/(5*q.setup.δ)))^2

theorem end_maximal (q : Plan β) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ EndMaximal q C D :=
  end_fourth (mul_pos (by norm_num : (0:ℝ) < 5) q.setup.pos) zero_le_one

theorem end_short (k : ℕ) (hk : k < r.k) (hs : r.t r.k ≤ 1) (h₂ : 2 ≤ (⌊i.length⌋₊:ℝ)) :
    r.t (k+1)/(⌊i.length⌋₊:ℝ)^2 ≤ 1 :=
  (div_le_one (sq_pos_of_pos (by linarith only [h₂]))).mpr <|
    (r.increasing hk le_rfl).trans (hs.trans (one_le_pow₀ (by linarith only [h₂])))

theorem TerminalSample.top {C D : ℝ} (p : ℕ)
    (h : TerminalSample (physical W φ m L B N i c x hG hn r) z)
    (hc : 0 ≤ C) (hD : 0 ≤ D) (hh : EndMaximal q C D)
    (h₂ : 2 ≤ (⌊i.length⌋₊:ℝ)) (hi : i.length ≤ 2*N)
    (hs : r.t r.k ≤ 1) (hπ : 2*Real.pi*Real.sqrt (r.t r.k) ≤ 1)
    (hk : k < r.k) (he : r.t r.k ≤ (i.length^p)^2 * r.t (k+1)) :
    fourth (smoothAt r hn k ((physical W φ m L B N i c x hG hn r).plainVector z)) ≤
      ((r.t r.k)^2*topFee C D (5*q.setup.δ) N p)^2 := by
  obtain ⟨v,hv⟩ := h.inverse
  rw [hv]
  let b := physical W φ m L B N i c x hG hn r
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  have hd : (b.pre r.k).ref.D = (matrixKinetic G hG).D :=
    congrArg Kinetic.D ((m.rule W r (matrixHeat G hG) ⌊i.length⌋₊).principal r hn d r.k)
  have hi' := i.length_pos
  have hn' := (Nat.floor_le hi'.le).trans hi
  refine (hh (r.pos _) hs hπ (b.pre r.k) z hG hd h.prepared v (r.pos (k+1)) hn
    (end_short i r k hk hs h₂) (r.increasing hk le_rfl) he (by positivity)).trans ?_
  have hδ := q.setup.pos
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) 2
  unfold topFee
  apply le_add_of_nonneg_of_le zero_le_one
  gcongr

end Critical.Shield.Method

