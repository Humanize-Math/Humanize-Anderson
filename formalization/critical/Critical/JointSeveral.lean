import Critical.JointNested

/-! A prescribed finite list of active cells, one at each of its
levels, has exponentially small probability on the actual joint noise
space. No independence of nearby cells is assumed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def wellPlaced (c R : ℝ) : Prop :=
  ∀ j < b.k, ∀ x : UnitTorus,
    m.Stable i b B c (matrixKinetic G hG) (matrixHeat G hG) hn j x
      (R*Real.sqrt (b.t (j+1)))

def groupRate (β γ : ℝ) := min (β/2) γ

def fired (c : ℝ) (u : ∀ j, Fin (b.tiles j).n) (j : ℕ) :=
  m.active W φ i b B c (matrixKinetic G hG) (matrixHeat G hG) hn j (u j)

def ListPrice (c A : ℝ) (J : ℕ) : Prop :=
  ∀ (u : ∀ j, Fin (b.tiles j).n) (s : Finset ℕ), (∀ j ∈ s, j+1 < b.k) → J ≤ s.card →
    (supply P).real (Cloud.simultaneous (m.fired W φ i b hn hG c u) s) ≤ A

theorem several (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (hγ : 0 < γ)
    (hs : m.SmallInput W φ i b hn hG c κ γ H)
    (hw : m.wellPlaced i b hn hG c R)
    {ξ : ℝ} (hv : Regular (physical W φ m L B N i c ξ hG hn b))
    (ht : ∀ j < b.k, (physical W φ m L B N i c ξ hG hn b).trusted (supply P) j)
    {h : ℕ} (hsep : ∀ l j : ℕ, l+h < j → j < b.k →
      (2*R+m.spreadAt φ L B R + m.separation φ L B)*Real.sqrt (b.t (l+1)) ≤
        κ*Real.sqrt (b.t (j+1)))
    (k : ℕ) (hk : 0 < k) :
    m.ListPrice W φ i b hn hG c
      (Real.exp (-groupRate β γ*i.length)^k + k*Real.exp (-H*i.length)) ((h+1)*k*k) := by
  intro u s hvalid hc
  let p := physical W φ m L B N i c ξ hG hn b
  let x (j : ℕ) := (b.tiles j).center (u j)
  let w (j : ℕ) := m.spreadAt φ L B R * Real.sqrt (b.t (j+1))
  let E := m.alerts W φ i b hn hG c R x
  let F := m.fired W φ i b hn hG c u
  let a := Real.exp (-groupRate β γ*i.length)
  let e := Real.exp (-H*i.length)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_min (half_pos q.setup.beta).le hγ.le)) i.length_pos.le)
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
      m.major_loose W φ i b B c _ _ _ _ (mul_pos hr (Real.sqrt_pos.mpr (b.pos _)))
        (hw j hjk _)
    have hprice : (supply P).real (E j) ≤ a := by
      let v : Visit (supply P) (fun _ : Course (Space Ω) m => True) :=
        ⟨p,trivial,j+1,hj',u _,fun l hl => (ht l (hl.trans hj')).safe⟩
      have hprev : v.Trusted := fun l hl => ht l (hl.trans hj')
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
    · have hsmall := m.near_alerts W φ i b hn hG hl hb hr x hjk (u j) hs hrel h₀ hjt
        (fun l hl => hsep l j (hg l (Finset.mem_insert_of_mem hl) j
          (Finset.mem_insert_self _ _) (hjt l hl)) hjk)
        (Cloud.together.mono _ _ hy (Finset.subset_insert _ _))
      exact hsmall.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) i.length_pos.le))
        measureReal_nonneg) le_rfl)
    have hi : IndepSet (E j) (Cloud.simultaneous E t) (supply P) :=
      m.far_alerts W φ i b hn hG hl hb hr x hjk hjt (fun l hl =>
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
