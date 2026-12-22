import PaperAlignment.PrefixPhysical

/-! The installed rate corresponds to nu = 1/50. This is different
from the numerical example in the manuscript. We prove the required
strict transport margin and record the precise loss from 1/100. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}

def paperRate (ν u : ℝ) := (1-ν)*sobolevSq / (2*variance u)

theorem rate_identity (u ν : ℝ) :
    paperRate ν u = 8/3*(1-ν)*u := by
  unfold paperRate variance sobolevSq
  field_simp
  ring

theorem rate_comparison (u : ℝ) :
    rate u = paperRate (1/50) u ∧
    paperRate (1/100) u - rate u = 2/75*u ∧
    1/100 < 1-Real.sqrt (1-1/50) := by
  rw [rate_identity u,rate_identity u,rate]
  refine ⟨by ring,by ring,?_⟩
  have hr : Real.sqrt (1-1/50) < 99/100 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 99/100)).mpr (by norm_num)
  linarith

theorem physical_margin (ha : a.Origin W φ L B) (hj : j < a.r.k) :
    let t := elapsed a.i a.τ (a.r.t (j+1))
    0 < 1+a.x-t ∧ 2*(1-t)+β/4 < paperRate (1/50) (1+a.x-t) := by
  have hm := (ha.regular.margin j hj).1
  have hp := q.beta
  have h₀ : 0 < 1+a.x-elapsed a.i a.τ (a.r.t (j+1)) :=
    (div_pos hp (by norm_num : (0:ℝ)<3)).trans_le hm
  refine ⟨h₀,?_⟩
  rw [rate_identity _]
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hh,hm,hx,rfl⟩ := ha
  change j < r.k at hj
  let t := elapsed i (micro L B i) (r.t (j+1))
  have hw : Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have he : β*N ≤ Real.log (1/Real.sqrt (r.t (j+1))) := by
    have hh := Real.log_le_log (Real.sqrt_pos.mpr (r.pos _)) hw
    rw [Real.log_exp] at hh
    rw [one_div,Real.log_inv]
    linarith only [hh]
  have hl := Seed.location (i := i) (r.pos (j+1)) start.hl start.hb start.offset
  have ht : 19/40*β ≤ 1-t := by
    apply le_of_mul_le_mul_left _ i.length_pos
    unfold t
    linarith only [hl,he,mul_le_mul_of_nonneg_left start.high hp.le]
  change 2*(1-t)+β/4 < 8/3*(1-1/50)*(1+x-t)
  linarith only [hp,ht,(abs_le.mp hx).1]

def ActiveCell (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (j : ℕ) (u : Fin (a.r.tiles j).n) :=
  {ω : Space Ω | ∃ x, dist x ((a.r.tiles j).center u) ≤ Real.sqrt (a.r.t (j+1)) ∧
    m.amplitude W a.r a.a ⌊a.i.length⌋₊ j (a.pre j) ω x ≠ 0}

def ClosedCell (a : Course (Space Ω) m) (j : ℕ) (u : Fin (a.r.tiles j).n) :=
  let t := a.r.t (j+1)
  let r := Real.sqrt t
  let δ := 10*q.setup.δ
  let f := Frozen.pick (mul_pos (by norm_num) q.setup.pos) q.setup.small a.a
  {ω : Space Ω | ∃ y, dist y ((a.r.tiles j).center u) ≤ 2*r ∧
    (m.H-2 ≤ (m.probes r).run (a.pre j) f t (m.C*⌊a.i.length⌋₊*r) ω y ∨
      Screen.rayleigh f (Screen.form ((a.pre j).A ω)) t (testing (m.width.B*r) y) ≤ 7*δ)}

theorem closed_relaxed (ha : a.Origin W φ L B) (hj : j < a.r.k)
    (u : Fin (a.r.tiles j).n) :
    ClosedCell a j u ⊆ (a.site j u).relaxed := by
  rintro ω ⟨y,hy,h⟩
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have ht := a.r.pos (j+1)
  have hg := ha.regular.gap j hj _ (a.r.step j hj).1 le_rfl ω
  have hb := Frozen.above hd q.setup.small a.a
  refine ⟨y,hy,?_⟩
  rcases h with h|h
  · exact Or.inl (h.trans (hb.score ht hd _ _ hg _ _))
  · right
    apply le_of_not_gt
    intro hn
    exact (not_le_of_gt hn) ((hb.ray ht (lt_trans (by positivity) hn) le_rfl).trans h)

theorem priced_cells (ha : a.Origin W φ L B) (hk : k ≤ a.r.k)
    (hs : priorSafe a P k) (hj : j < k) (u : Fin (a.r.tiles j).n) :
    let t := elapsed a.i a.τ (a.r.t (j+1))
    let I := paperRate (1/50) (1+a.x-t)
    2*(1-t)+β/4 < I ∧ (supply P).real
      (ActiveCell W a j u ∪ ClosedCell a j u ∪ (a.site j u).relaxed) ≤
        Real.exp (-I*a.i.length) := by
  have ht := physical_margin ha (hj.trans_le hk)
  refine ⟨ht.2,?_⟩
  have hu : ActiveCell W a j u ⊆ (a.site j u).relaxed := by
    rintro ω ⟨x,hx,h⟩
    exact (a.site j u).included (m.activated W a.r a.a j (a.pre j) ω _ x hx h)
  rw [← (rate_comparison _).1]
  refine (measureReal_mono (union_subset (union_subset hu
    (closed_relaxed ha (hj.trans_le hk) u)) subset_rfl)).trans ?_
  exact (hs j hj u).trans_eq (a.site j u).price.symm

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.priced_cells