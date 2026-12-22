import Critical.JointVolume

/-! No occupied-volume or same-level sparsity hypothesis occurs in
the good history event. The probability of failing the required
packing bound is paid from the earlier relaxed alarm estimates. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c x S K : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def spread (J p : ℕ) := (i.length^packingPower J p)^2

def goodLayers (c : ℝ) (J p : ℕ) (z : Space Ω) : Prop :=
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let n : ℝ := ⌊i.length⌋₊
  let F := m.masksAt W φ i b d a hn c z
  let Q := fun k => (m.live W φ i b B c d a hn k).start
  m.cloud b F n (spread i J p) J ∧ ∀ k < b.k,
    m.clean i b (n := n) a k (Q k) z ∧ m.spatial i b (sensorRef q.setup a) (i.length^p) k ((Q k).A z)

def fewBad (c : ℝ) (J p : ℕ) : Prop :=
  (supply P).real {z | ¬ m.goodLayers W φ i b hn hG c J p z} ≤
    Real.exp (-(m.badRate+1)*N)

theorem oneHistory_of_good {J p : ℕ} (hk : 0 ≤ K) (hL : 4 ≤ i.length)
    (ht : 128*(256*K*(m.C+4)^4) ≤ i.length)
    (hs : 0 < S) (hs' : S ≤ i.length)
    (he : Real.exp (-2*β*N) ≤ (1/2:ℝ)^2) {z : Space Ω}
    (h : m.goodLayers W φ i b hn hG c J p z)
    (hp : m.packed W φ i b hn hG c (i.length^(packingPower J p+1)) K z) :
    m.OneHistory W φ i b hn hG c S (spread i J p) (i.length^p) J z := by
  refine ⟨h.1,fun k hkt => ⟨?_,h.2 k hkt⟩⟩
  have hi := i.length_pos
  have hl : 1 ≤ i.length := by linarith only [hL]
  have hd := one_le_pow₀ (n := packingPower J p) hl
  refine m.covering_sparse b _ hn hd hk (by positivity) he hkt ?_
    (m.packing_cost J p hk hl hn (Nat.floor_le hi.le) hs hs' ht)
  intro l hl'
  apply uncrowded.local b _ hp _ (show l+1 < b.k from lt_of_le_of_lt hl' hkt)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hL (pow_nonneg hi.le (packingPower J p)),hd]

theorem history_rare (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (J p : ℕ) :
    ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (b : Mesh q.setup N (micro L B i)),
      let u := physical W φ m L B N i c x hG hn b
      u.Origin W φ L B →
      (∀ j < b.k, u.trusted (supply P) j) →
      m.fewBad W φ i b hn hG c J p → ∀ S : ℝ, 0 < S → S ≤ N →
      m.RareHistory W φ i b hn hG c S (spread i J p) (i.length^p) J := by
  obtain ⟨K,hk,h⟩ := m.packing_rare W φ prof hl hb (m.badRate+1)
  filter_upwards [h (packingPower J p+1),eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (128*(256*K*(m.C+4)^4)),eventually_ge_atTop (2/β)]
    with N hp hN ht hβ
  intro i c x G hG hn b u hu hprev hgood S hs hs'
  have hl' : N ≤ i.length := hu.start.low
  have he : Real.exp (-2*β*N) ≤ (1/2:ℝ)^2 := by
    rw [show -2*β*N = -(2*β*N) by ring,Real.exp_neg,← one_div]
    have hpos := Real.exp_pos (2*β*N)
    rw [div_le_iff₀ hpos]
    linarith only [Real.add_one_le_exp (2*β*N),(div_le_iff₀ q.setup.beta).mp hβ]
  have he' : Real.exp (-(m.badRate+1)*N) ≤ Real.exp (-m.badRate*N)/4 := by
    rw [show -(m.badRate+1)*N = -m.badRate*N+(-N) by ring,
      Real.exp_add,Real.exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      (by linarith only [hN,Real.add_one_le_exp N])
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (show (supply P).real {z | ¬ m.goodLayers W φ i b hn hG c J p z} ≤ _
      from hgood) (hp hG hn b hu hprev)).trans ?_))
  · intro z hz
    by_cases h : m.goodLayers W φ i b hn hG c J p z
    · exact Or.inr fun hf => hz (m.oneHistory_of_good W φ i b hn hG hk.le
        (hN.trans hl') (ht.trans hl') hs (hs'.trans hl') he h hf)
    exact Or.inl h
  linarith only [he']

end Critical.Shield.Method
