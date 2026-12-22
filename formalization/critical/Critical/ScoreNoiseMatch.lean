import Critical.ScoreNoiseReplay

/-!
# Exact replay at fixed codes

The decoded record determines the smoothed mask inputs. Subtracting the
predictable means gives the auxiliary field that a tape must contain.
Induction proves equality of the resulting operators, including both
Bernoulli toggles, whenever the ordinary replay has the stated gaps and
the auxiliary clipping is inactive.
-/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Seed TopologicalSpace
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 690000

variable {β N τ : ℝ} {s : Setup β} {q : Parameters} {r : Mesh s N τ} {m : Method s}
  {j : ℕ} (b : Replay q m r j)

def pastCode (z : State ℕ (j+1)) (k : ℕ) (hk : k < j+1) : State ℕ k :=
  (sliceCode z.1 k hk.le,z.2)

theorem measurable_pastCode (k : ℕ) (hk : k < j+1) :
    Measurable (fun z : State ℕ (j+1) => pastCode z k hk) :=
  ((measurable_sliceCode hk.le).comp measurable_fst).prodMk measurable_snd

def predict (k : ℕ) (hk : k < j+1) (z : State ℕ (j+1)) : C(UnitTorus,ℝ) :=
  let l := b.program.stages k hk
  ⟨l.signal.smooth m.d l.sqrt_pos (pastCode z k hk),l.signal.smooth_continuous _ _ _⟩

theorem measurable_predict (k : ℕ) (hk : k < j+1) : Measurable (b.predict k hk) := by
  apply Shield.measurable_field
  intro y
  let l := b.program.stages k hk
  exact (l.signal.smooth_measurable m.d l.sqrt_pos y).comp (measurable_pastCode k hk)

def residue (k : ℕ) (hk : k < j+1) (z : State ℕ (j+1)) : C(UnitTorus,ℝ) :=
  decoded q (r.t (k+1)) (z.1 ⟨k,hk⟩) - b.predict k hk z

theorem measurable_residue (k : ℕ) (hk : k < j+1) : Measurable (b.residue k hk) :=
  ((measurable_decoded q _).comp ((measurable_pi_apply (⟨k,hk⟩ : Fin (j+1))).comp measurable_fst)).sub
    (b.measurable_predict k hk)

structure Matches (z : State ℕ (j+1)) (u : Tape j) : Prop where
  head : u 0 = b.field z.2
  aux : ∀ k (hk : k < j+1), jitter r j q.N k u = b.residue k hk z

def Gapped (u : Tape j) : Prop :=
  ∀ k ≤ j, Screen.Lower b.a (Screen.form ((b.actual k).start.A u)) (r.t (k+1)) (q.δ/2)

def Small (u : Tape j) : Prop :=
  ∀ k ≤ j, ‖jitter r j q.N k u‖ ≤ 1/16

variable {b} {u : Tape j} {z : State ℕ (j+1)}

private theorem signal_eq (h : b.Matches z u) (hg : b.Gapped u) (k : ℕ) (hk : k < j+1)
    (he : ∀ l < k, b.actualMask l u = (codePaint q r (j+1)).m l z.1) :
    (b.program.stages k hk).signal.F (pastCode z k hk) =
      (m.test r b.a q.N k (b.actual k).start).F u := by
  have hp := b.prior (x := sliceCode z.1 k hk.le) h.head (fun l hl => by
    have hn : l < j+1 := hl.trans hk
    rw [he l hl]
    simp only [codePaint,dif_pos hn,dif_pos hl,sliceCode]
    rfl)
  let w := Real.sqrt (r.t (k+1))
  have ha : (b.actual k).start.A u = (b.previous k).sample.A (pastCode z k hk) := hp
  have hc := hg k (by omega)
  have ha' : Shield.Frozen.Above b.a (sensorRef s b.a) :=
    Shield.Frozen.above (mul_pos (by norm_num) s.pos) s.small _
  have hcs := ha'.score (r.pos (k+1)) (half_pos q.gap) (m.probes w)
    (b.actual k).start hc (m.C*q.N*w)
  have hc' := ha'.lower (r.pos (k+1)) hc
  rw [ha] at hc'
  funext y
  change ((m.probes w).cappedChoice (b.previous k).sample (sensorRef s b.a) (r.pos (k+1))
    q.δ (m.width.B*w) (m.C*q.N*w) q.H q.d).F (pastCode z k hk) y = _
  rw [Probes.cappedChoice_eq _ _ _ _ q.gap _ _ _ _ _ hc']
  simp only [Method.test, Shield.Frozen.guarded]
  rw [min_eq_right (hcs y)]
  simp only [Probes.choice,Probes.run,ha,b.threshold,b.cutoff,w]

private theorem next (h : b.Matches z u) (hg : b.Gapped u) (hs : Small (q := q) (r := r) u)
    (k : ℕ) (hk : k < j+1) (he : ∀ l < k, b.actualMask l u = (codePaint q r (j+1)).m l z.1) :
    b.actualMask k u = (codePaint q r (j+1)).m k z.1 := by
  have hF := signal_eq h hg k hk he
  have hm : b.predict k hk z =
      ⟨(m.test r b.a q.N k (b.actual k).start).smooth m.d (Real.sqrt_pos.mpr (r.pos (k+1))) u,
       (m.test r b.a q.N k (b.actual k).start).smooth_continuous _ _ _⟩ := by
    ext y
    change (b.program.stages k hk).signal.smooth m.d (Real.sqrt_pos.mpr (r.pos (k+1)))
      (pastCode z k hk) y = (m.test r b.a q.N k (b.actual k).start).smooth m.d _ u y
    rw [Choice.smooth,Choice.smooth,hF]
  rw [actualMask,Rule.equation]
  ext y
  have hsmall : |jitter r j q.N k u y| ≤ 1/16 := by
    rw [← Real.norm_eq_abs]
    exact ((jitter r j q.N k u).norm_coe_le_norm y).trans (hs _ (by omega))
  simp only [codePaint,dif_pos hk]
  change ψ ((m.test r b.a q.N k (b.actual k).start).smooth m.d _ u y +
    j₀ (jitter r j q.N k u y)) = ψ (decoded q (r.t (k+1)) (z.1 ⟨k,hk⟩) y)
  rw [j₀_small hsmall,h.aux k hk,residue,ContinuousMap.sub_apply,hm]
  exact congrArg ψ (add_sub_cancel _ _)

theorem Matches.masks (h : b.Matches z u) (hg : b.Gapped u) (hs : Small (q := q) (r := r) u)
    (k : ℕ) (hk : k ≤ j) :
    b.actualMask k u = (codePaint q r (j+1)).m k z.1 := by
  induction k using Nat.strong_induction_on with
  | h k ih => exact next h hg hs k (by omega) fun l hl => ih l hl (by omega)

theorem Matches.same_sample (h : b.Matches z u) (hg : b.Gapped u)
    (hs : Small (q := q) (r := r) u) (x : Cells.Mask (r.tiles j).n) :
    ((b.actual j).sample x).V u = b.correctionAt z.1 x - b.bare z.2 :=
  b.final_potential h.head (h.masks hg hs) x

end Critical.ScoreNoise.Replay
