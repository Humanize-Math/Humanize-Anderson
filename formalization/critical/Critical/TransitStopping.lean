import Critical.TransitSlope

/-! A returning branch is tested only on a physical trajectory
staying below the cap. The mesh needed for the non-exit lemma
exists by the lower bound on the observation length. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitStoppingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) {β : ℝ} (s : Seed.Plan β) (m : Method s.setup)
open Method Alarm

def ActivePoint {N : ℝ} (B J : ℝ) (r : Contact.Rates) (p : Record.Point N 2) : Prop :=
  ∃ (v : Seed.Mesh s.setup N (Seed.micro (2+1) B p.i))
    (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
    let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    let a := Alarm.physical W φ m (2+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube) hn v
    withinCap a P (r.height φ β J*p.g^2) (v.k+1) ∧ priorSafe a P v.k

def Launches (i : Cutoff) (x : ℝ) (j : ℕ) (B J : ℝ) (r : Contact.Rates) : Prop :=
  ∃ (N : ℝ) (p : Record.Point N 2),
    p.i = q.cutoffAt i x j ∧
    p.c = (if j < i.last then (q.point j (q.record i x j)).c else x) ∧
    p.G = q.matrixAt i x j ∧ |p.c-1| < J*p.g^2/p.i.ε^2 ∧
    ActivePoint φ W s m B J r p

variable {φ W q s m} {N B J : ℝ} {r : Contact.Rates} {X : Prop}

theorem point_return (p : Record.Point N 2)
    (hb : 0 < B) (hN : 8*(2+1+B+1)+2 ≤ N)
    (h : ActivePoint φ W s m B J r p → X) :
    Survey.NoExit W φ s m r B J p X := by
  obtain ⟨v⟩ := Seed.mesh s.setup (by norm_num : (0:ℝ) ≤ 2+1) hb hN
    p.size.length.ge (p.size.length.le.trans (by linarith only [hN,hb]))
  refine ⟨v,?_⟩
  intro t _ _ _
  dsimp only
  exact fun hc hs => h ⟨v,t.good.2.1.1,hc,hs⟩

theorem upper_return (r : Contact.Rates) (hb : 0 < B) (v : Chart)
    {i : Cutoff} {x : ℝ} {j : ℕ} (hj : j < i.last) (hn : 8*(2+1+B+1)+2 ≤ scale j)
    (h : (v.dimensions v.rate (by norm_num : (0:ℝ) < 2)).Launches φ W s m i x (j+1) B J r → X) :
    let q := v.dimensions v.rate (by norm_num : (0:ℝ) < 2)
    if j+1 = i.last then
      |x-1| < J*(coupling i.strength i.ε)^2/i.ε^2 →
        ∀ p : Record.Point i.length 2, p.i = i → p.c = x → p.G = 1 →
          Survey.NoExit W φ s m r B J p X
    else
      let p := q.point (j+1) (q.record i x (j+1))
      |p.c-1| < J*p.g^2/p.i.ε^2 → Survey.NoExit W φ s m r B J p X := by
  intro q
  have hh := hn.trans (scale_mono (Nat.le_succ j))
  split
  · rename_i he
    intro hx p hi hc hg
    apply point_return p hb (hh.trans ((scale_mono he.le).trans (dyadic_of_lt hj).1))
    intro ha
    have hu := not_lt.mpr he.ge
    refine h ⟨_,p,by rwa [cutoffAt,if_neg hu],by rwa [if_neg hu],
      by rwa [matrixAt,if_neg hu],?_,ha⟩
    rwa [Record.Point.g,hc,hi]
  · rename_i he
    intro _ hx
    have hm := lt_of_le_of_ne hj he
    let t := (q.record i x (j+1)).point (j+1) 2 (by norm_num)
    have h₀ : Survey.NoExit W φ s m r B J t X := by
      apply point_return t hb hh
      intro ha
      exact h ⟨_,t,by rw [cutoffAt,if_pos hm];rfl,by rw [if_pos hm];rfl,
        by rw [matrixAt,if_pos hm];rfl,hx,ha⟩
    exact h₀

end Critical.Trajectory.Chart
