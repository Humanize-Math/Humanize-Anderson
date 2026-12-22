import Critical.AnnulusFrozenAlerts

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance annulusFrozenPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

local notation "a₀" => matrixHeat G hG

/-- On a regular pure trajectory the physical guarded decisions and
the single preselected symbol generate identical states up to the last layer. -/
theorem locked_prior {ξ : ℝ}
    (hv : Regular (Locked.physical W φ m L B N i c ξ hG hn b)) {j : ℕ} (hj : j ≤ b.k) :
    m.prior W b (a₀) hn (original W φ i B c (matrixKinetic G hG)) j =
      (Locked.physical W φ m L B N i c ξ hG hn b).pre j := by
  let d := original W φ i B c (matrixKinetic G hG)
  let f := Locked.rule W m b (a₀) (⌊i.length⌋₊:ℝ)
  let g := m.rule W b (a₀) (⌊i.length⌋₊:ℝ)
  refine (Frozen.coincide b f g hn d ?_ j hj).symm
  intro k hk e
  exact (Frozen.decision_eq W m b (a₀) k e
    (fun z => hv.gap k hk _ (b.step _ hk).1 le_rfl z)).symm

def lockedPlaced (c R : ℝ) : Prop :=
  ∀ j < b.k, ∀ x : UnitTorus,
    m.Stable i b B c (matrixKinetic G hG) (a₀) hn j x
      (R*Real.sqrt (b.t (j+1)))

def lockedFired (c : ℝ) (u : ∀ j, Fin (b.tiles j).n) (j : ℕ) :=
  m.active W φ i b B c (matrixKinetic G hG) (a₀) hn j (u j)

private theorem locked_relaxed {ξ : ℝ}
    (hv : Regular (Locked.physical W φ m L B N i c ξ hG hn b)) {j : ℕ} (hj : j < b.k)
    (u : Fin (b.tiles j).n) :
    m.loose W φ i b B c (matrixKinetic G hG) (a₀) hn j ((b.tiles j).center u) ⊆
      ((Locked.physical W φ m L B N i c ξ hG hn b).site j u).relaxed := by
  unfold loose
  dsimp only
  rw [m.locked_prior W φ i b hn hG hv hj.le]
  exact Set.Subset.rfl

def LockedPrice (e : ℕ) (c A : ℝ) (J : ℕ) : Prop :=
  ∀ (u : ∀ j, Fin (b.tiles j).n) (s : Finset ℕ), (∀ j ∈ s, j+1 < b.k) → (∀ j ∈ s, j < e) → J ≤ s.card →
    (supply P).real (Cloud.simultaneous (m.lockedFired W φ i b hn hG c u) s) ≤ A

theorem several_locked {e : ℕ} (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (hκ : 0 < κ)
    (hw : m.lockedPlaced i b hn hG c R)
    {ξ : ℝ} (hv : Regular (Locked.physical W φ m L B N i c ξ hG hn b))
    (hs : Cloud.LocalPrice W φ (Locked.physical W φ m L B N i c ξ hG hn b) e κ H)
    (ht : ∀ j < e, (Locked.physical W φ m L B N i c ξ hG hn b).trusted (supply P) j)
    {h : ℕ} (hsep : ∀ l j : ℕ, l+h < j → j < b.k →
      (2*R+m.spreadAt φ L B R + m.separation φ L B)*Real.sqrt (b.t (l+1)) ≤
        κ*Real.sqrt (b.t (j+1)))
    (k : ℕ) (hk : 0 < k) :
    m.LockedPrice W φ i b hn hG e c
      (Real.exp (-groupRate β κ*i.length)^k + k*Real.exp (-H*i.length)) ((h+1)*k*k) := by
  intro u s hvalid hpast hc
  let p := Locked.physical W φ m L B N i c ξ hG hn b
  let x (j : ℕ) := (b.tiles j).center (u j)
  let w (j : ℕ) := m.spreadAt φ L B R * Real.sqrt (b.t (j+1))
  let E := m.lockedAlerts W φ i b hn hG c R x
  let F := m.lockedFired W φ i b hn hG c u
  let a := Real.exp (-groupRate β κ*i.length)
  let e := Real.exp (-H*i.length)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_min (half_pos q.setup.beta).le hκ.le)) i.length_pos.le)
  have hsub : Cloud.simultaneous F s ⊆ Cloud.simultaneous E s := by
    intro z hz
    refine Set.mem_iInter₂.mpr fun j hj => ?_
    exact m.active_major W φ i b B c _ _ _ _ _ (mul_pos hr (Real.sqrt_pos.mpr (b.pos _)))
      (hw j (Nat.lt_of_succ_lt (hvalid _ hj)) _) (Set.mem_iInter₂.mp hz j hj)
  have ctrl : Cloud.control (supply P) E x w a e h s := by
    intro j hj t _ hjt hsplit
    have hj' := hvalid j hj
    have hjk := Nat.lt_of_succ_lt hj'
    have hrel : E j ⊆ (p.site j (u j)).relaxed :=
      (m.major_loose W φ i b B c _ _ _ _ (mul_pos hr (Real.sqrt_pos.mpr (b.pos _)))
        (hw j hjk _)).trans (m.locked_relaxed W φ i b hn hG hv hjk (u j))
    have hprice : (supply P).real (E j) ≤ a := by
      let v : Visit (supply P) (fun _ : Course (Space Ω) m => True) :=
        ⟨p,trivial,j+1,hj',u _,fun l hl => (ht l (hl.trans_le (hpast j hj))).safe⟩
      have hprev : v.Trusted := fun l hl => ht l (hl.trans_le (hpast j hj))
      refine (measureReal_mono hrel).trans ?_
      have he := hprev.price hv j (Nat.lt_succ_self j) (u j)
      have hd : (supply P).real (p.site j (u j)).relaxed ≤ Real.exp (-(β/2)*i.length) := by
        simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top he
      exact hd.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) i.length_pos.le))
    rcases t.eq_empty_or_nonempty with h₀|h₀
    · subst t
      simpa [Cloud.simultaneous] using hprice.trans (le_add_of_nonneg_right he)
    rcases hsplit with ⟨hg,hy⟩|hf
    · have hsmall := m.locked_near W φ i b hn hG hl hb hr x hjk (u j) (hpast j hj) hs hrel h₀ hjt
        (fun l hl => hsep l j (hg l (Finset.mem_insert_of_mem hl) j
          (Finset.mem_insert_self _ _) (hjt l hl)) hjk)
        (Cloud.together.mono _ _ hy (Finset.subset_insert _ _))
      exact hsmall.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) i.length_pos.le))
        measureReal_nonneg) le_rfl)
    have hi : IndepSet (E j) (Cloud.simultaneous E t) (supply P) :=
      m.locked_far W φ i b hn hG hl hb hr x hjk hjt (fun l hl =>
        hf l (Finset.mem_insert_of_mem hl) j (Finset.mem_insert_self _ _) (hjt l hl))
    have heq : (supply P).real (E j ∩ Cloud.simultaneous E t) =
        (supply P).real (E j)*(supply P).real (Cloud.simultaneous E t) := by
      rw [Measure.real,hi.measure_inter_eq_mul,ENNReal.toReal_mul]
      rfl
    exact heq.trans_le ((mul_le_mul_of_nonneg_right hprice measureReal_nonneg).trans
      (le_add_of_nonneg_right he))
  exact (measureReal_mono hsub).trans (Cloud.crowded ctrl (Real.exp_pos _).le ha he
    (fun _ => mul_nonneg (m.spreadAt_pos φ hr).le (Real.sqrt_nonneg _)) k hk hc)

end Critical.Shield.Method
