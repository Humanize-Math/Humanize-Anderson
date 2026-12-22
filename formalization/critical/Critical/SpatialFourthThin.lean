import Critical.AnnulusFrozenPast
import Critical.JointCrowded

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance spatialFourthThinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "a₀" => matrixHeat G hG
local notation "p₀" => matrixHeat G hG



private theorem lifted_relaxed {ξ : ℝ}
    (hv : Regular (Locked.physical W φ m L B N i c ξ hG hn b)) {j : ℕ} (hj : j < b.k)
    (u : Fin (b.tiles j).n) :
    m.loose W φ i b B c (matrixKinetic G hG) (p₀) hn j ((b.tiles j).center u) ⊆
      ((Locked.physical W φ m L B N i c ξ hG hn b).site j u).relaxed := by
  unfold loose
  dsimp only
  rw [m.locked_prior W φ i b hn hG hv hj.le]
  exact Set.Subset.rfl

theorem thinned_row {k j J : ℕ} {D : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R)
    (hw : m.lockedPlaced i b hn hG c R) {ξ : ℝ}
    (hv : Regular (Locked.physical W φ m L B N i c ξ hG hn b))
    (ht : ∀ j < k, (Locked.physical W φ m L B N i c ξ hG hn b).trusted (supply P) j)
    (hj : j+1 < b.k) (hk : j < k) (u : Fin (b.tiles (j+1)).n)
    (hD : 0 < D) :
    let F := m.masksAt W φ i b (matrixKinetic G hG) (p₀) hn c
    let K := m.spreadAt φ L B R
    (supply P).real {z | (J:ℝ)*(2*(K+1)+1)^4 < ((rowCells b (F z) D j u).card:ℝ)} ≤
      ((2*D+1)^4)^J * Real.exp (-(β/2*J)*i.length) := by
  intro F K
  let p := Locked.physical W φ m L B N i c ξ hG hn b
  let v : Visit (supply P) (fun _ : Course (Space Ω) m => True) :=
    ⟨p,trivial,j+1,hj,u,fun l hl => (ht l (hl.trans_le hk)).safe⟩
  have hprev : v.Trusted := fun l hl => ht l (hl.trans_le hk)
  let w := Real.sqrt (b.t (j+1))
  have hw' : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  let y (a : Fin (b.tiles j).n) := (b.tiles j).center a
  let z := (b.tiles (j+1)).center u
  let I := Finset.univ.filter fun i => z ∈ Metric.ball (y i) (D*w)
  have hj' := Nat.lt_of_succ_lt hj
  let t : PackWindow v := {
    j := j
    old := Nat.lt_succ_self j
    cells := I
    separation := K*w
    active := m.active W φ i b B c (matrixKinetic G hG) (p₀) hn j
    upper p := m.major W φ i b B c (matrixKinetic G hG) (p₀) hn j (y p) (R*w)
    inside p := m.active_major W φ i b B c _ _ _ _ p (mul_pos hr hw') (hw j hj' _)
    relaxed p := (m.major_loose W φ i b B c _ _ _ _ (mul_pos hr hw') (hw j hj' _)).trans
      (m.lifted_relaxed W φ i b hn hG hv hj' p)
    independent := by
      intro k' u' hdist
      refine major_family W φ i m b B c (matrixKinetic G hG) (p₀) hn j hj'
        (fun a : Fin k' => y (u' a).val) (mul_pos hr hw') ?_
      intro r₁ r₂ hr₁
      refine lt_of_le_of_lt ?_ (hdist hr₁)
      have hh := m.separation_bound φ i b hl hb le_rfl j hj'
      have hi' := m.cellRadius_pos b zero_lt_one j
      unfold K w spreadAt
      linarith only [hh,hi'] }
  have hu : w ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using b.unit _ hj'⟩
  have he := (b.tiles j).overlap hw' hu hD z
  simp only [Set.indicator,Finset.sum_boole] at he
  refine le_trans (measureReal_mono ?_) ((t.estimate hprev hv J).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) he J) (Real.exp_pos _).le))
  intro ξ hξ
  by_contra ht'
  exact not_lt_of_ge (t.count (m.spreadAt_pos φ hr).le (le_refl (K*w)) J ht') hξ

end Critical.Shield.Method
