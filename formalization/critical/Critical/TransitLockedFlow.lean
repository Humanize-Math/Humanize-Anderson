import Critical.AnnulusFrozenAlarm
import Critical.AnnulusFrozenPure
import Critical.AlarmPrefix

noncomputable section
namespace Critical.Shield.Locked
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitLockedFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 400000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)


/-- Select the decision symbol once at the beginning of a trajectory.
This symbol is not recomputed from the evolving potential. -/
def symbol (s : Setup β) (a : HeatSymbol) :=
  Frozen.pick (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a

def rule (a : HeatSymbol) (n : ℝ) := m.rawRule W r (symbol s a) n

/-- All recorded data and inverse observations retain the physical symbol. -/
def course (i : Cutoff) (x : ℝ) (a : HeatSymbol) (hn : 0 < n) (d : Sample (Space Ω)) :
    Course (Space Ω) m :=
  let f := rule W m r a n
  ⟨i,x,N,τ,r,a,fun j => (((f.flow r hn d).layer d j).start)⟩

def physical (φ : UnitTorusMollifier) (m : Method s) (L B N : ℝ)
    (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh s N (micro L B i)) : Course (Space Ω) m :=
  course W m r i x (matrixHeat G hG) hn
    (Seed.sample φ (Seed.copy W 0) B i c (matrixKinetic G hG))

theorem fixed_rule (ha : Frozen.Close (δ₀) a) :
    rule W m r a n = m.rule W r (Frozen.fixed (hd₀) s.small) n := by
  rw [rule,symbol,Frozen.pinned _ _ ha,Frozen.fixed_rule_eq W m r]

variable {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n)
  (d : Sample (Space Ω))
  (fit : Fits s N n m.width.B) (good : s.Good N n)
  (hg : d.ref.D = (matrixKinetic G hG).D) (hp : Principal d.ref)
  (hv : ∀ ω (χ : C(UnitTorus, ℂ)) u, d.V ω (torusMultiplication χ u) =
    torusMultiplication χ (d.V ω u))
include fit hg hv

theorem geometry (ω : Space Ω) :
    let a := matrixHeat G hG
    ((rule W m r a n).flow r hn d).Geometry d ω a :=
  Frozen.pure_geometry m r hG hn d _ (m.input W r n) (fun _ _ => rfl) fit hg hv ω

include good hp

theorem gap (ω : Space Ω) (hc : τ*‖d.V ω‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*s.δ/2)*r.t j) :
    let a := matrixHeat G hG
    let f := (rule W m r a n).flow r hn d
    Screen.Lower a (Screen.form (((f.layer d j).start).A ω)) t (10*s.δ) := by
  intro a f
  let e := f.run d ω hp hc good (geometry W m r hG hn d fit hg hv ω)
  have he : e.t j = r.t j := f.time d j
  exact e.evolution.at_radius hj (he.le.trans hl) (by rw [he]; exact hu)

variable (hc : ∀ ω, τ*‖d.V ω‖ ≤ 1/8)
include hc

theorem prefix_eq (j : ℕ) (hj : j ≤ r.k) :
    let a := matrixHeat G hG
    (((rule W m r a n).flow r hn d).layer d j).start =
      (((m.rule W r a n).flow r hn d).layer d j).start :=
  (Frozen.before_eq W m r hG hn d fit good hg hp hv hc j hj).symm

theorem current_mask (j : ℕ) (hj : j < r.k) :
    let a := matrixHeat G hG
    let l := (((rule W m r a n).flow r hn d).layer d j).start
    (rule W m r a n).m j l = (m.rule W r a n).m j l :=
  (Frozen.decision_eq W m r (matrixHeat G hG) j _
    (fun ω => gap W m r hG hn d fit good hg hp hv ω (hc ω) j hj.le _
      (r.step _ hj).1 (r.drift _ hj).2)).symm

theorem alarms (j : ℕ) (hj : j < r.k) (u : Fin (r.tiles j).n) :
    let a := matrixHeat G hG
    let f := rule W m r a n
    (((f.paint r hn d).masks r).cell j).event u ⊆
      {ω | m.alarm r a n j (((f.flow r hn d).layer d j).start) ((r.tiles j).center u) ω} := by
  intro a f ω hω
  obtain ⟨x,hx,h⟩ := ((f.paint r hn d).active_iff r j u ω).mp hω
  rw [f.equation] at h
  have he := current_mask W m r hG hn d fit good hg hp hv hc j hj
  dsimp only at he
  change ¬ f.m j (((f.flow r hn d).layer d j).start) ω x = 0 at h
  unfold f a at h
  rw [he] at h
  exact m.activated W r a j _ ω _ x (by rw [← hx]; exact (r.tiles j).near x) h

end Critical.Shield.Locked
