import Critical.AnnulusFrozenPanel
import Critical.TransitCloudCost

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance annulusFrozenPastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

theorem locked_regular {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
    {L B N c x : ℝ} {i : Cutoff} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
    (start : Start φ (Seed.copy W 0) q.setup L B N i)
    (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)
    (hx : |x| ≤ 2*β/1000) :
    Regular (Locked.physical W φ m L B N i c x hG hn r) := by
  refine ⟨?_,fun j hj => margin_interval r j hj start.hl start.hb start.high start.offset hx,?_⟩
  · change 1 < i.length
    linarith only [start.hl,start.hb,start.low,start.bottom]
  · intro k hk t hl hu z
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    exact Locked.gap W m r hG hn d fit start.good rfl hp (seed_commutes φ (Seed.copy W 0) B i c _)
      z (start.clipped hm _ _) k hk.le t hl (hu.trans (r.drift k hk).2)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem locked_price (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (H : ℝ)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φ m L B N i c x hG hn r
      Start φ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {e : ℕ},
      (∀ j < e, p.trusted (supply P) j) →
      Cloud.LocalPrice W φ p e κ (H+10) →
      m.LockedPrice W φ i r hn hG e c (Real.exp (-(H+9)*i.length)) J := by
  obtain ⟨K,C,b,hC,hb',hs⟩ := Alarm.OffBall.Collar.frozen_trials m prof
  obtain ⟨R,hr,hstab⟩ := m.uniform_stability K
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) hC hb'
  obtain ⟨h,hsep⟩ := shrink q.setup (2*R+m.spreadAt φ L B R + m.separation φ L B) hκ
  have ha : 0 < groupRate β κ := lt_min (half_pos q.setup.beta) hκ
  obtain ⟨k,hk⟩ := exists_nat_gt ((|H|+10)/groupRate β κ)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  have hk'' : H+10 ≤ (k:ℝ)*groupRate β κ := by
    exact (add_le_add (le_abs_self H) le_rfl).trans ((div_lt_iff₀ ha).mp hk).le
  refine ⟨(h+1)*k*k,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (k:ℝ)] with N hN hN'
  intro i c x G hG hn r p hp hm hd hv e ht hc u t hu hpast hcard
  have hL : (k:ℝ) ≤ i.length := hN'.trans hp.low
  have hw : m.lockedPlaced i r hn hG c R := fun j hj =>
    hstab i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j hj
      (hN i r _ hG hn hp.low hl hb hm rfl hd j hj)
  have he := m.several_locked W φ i r hn hG hl hb hr hκ hw
    hv hc ht (hsep r) k hk' u t hu hpast hcard
  have he' : Real.exp (-groupRate β κ*i.length)^k ≤ Real.exp (-(H+10)*i.length) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk'' i.length_pos.le]
  refine he.trans ((add_le_add he' le_rfl).trans ?_)
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right (show 1+(k:ℝ) ≤ Real.exp i.length by
    linarith only [hL,Real.add_one_le_exp i.length]) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem locked_past (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∀ d : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φ m L B N i c x hG hn r
      Start φ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, (∀ j < k, p.trusted (supply P) j) →
      Cloud.LocalPrice W φ p k κ (H+10) →
      (supply P).real {z | ¬ Cloud.CompactPast r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k J d i.length} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.locked_price W φ prof hl hb H hκ
  refine ⟨J,hJ,fun d => ?_⟩
  filter_upwards [h,Cloud.cost q.setup hH J (3+d),eventually_ge_atTop (4:ℝ)] with N hN hc h₁
  intro i c x G hG hn r p hp hm hd hv k ht hs
  have hi : N ≤ i.length := hp.low
  have hL := i.length_pos
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (by linarith only [h₁]) hp.offset q.setup.short
  let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  have he := Cloud.scattering_before r Y k J (by positivity : 0 < i.length^(3+d))
    (Real.exp_pos (-(H+9)*i.length)).le hcount (hN hG hn r hp hm hd hv ht hs)
  refine (measureReal_mono ?_).trans (he.trans (hc r i.length hi))
  intro z hz hsc
  exact hz (Cloud.compact_before r Y k J d (h₁.trans hi) (fun j y hy => ⟨y,rfl,hy⟩) hsc)


end Critical.Shield.Method
