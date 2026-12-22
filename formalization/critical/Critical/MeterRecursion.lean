import Critical.MeterUpdate

/-! Exact recursion for the directional velocity of the bounded part.
Every update differentiates the retained score terms at the preceding
physical operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix
namespace Gauge
variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open scoped ContinuousMap

def insertCLM (M t : ℝ) (T : UnitTorusOperator) :
    C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator :=
  let Z : UnitTorusOperator →L[ℂ] UnitTorusOperator := {
    toFun := Screen.correction M t T
    map_add' := by
      intro c d
      rw [Screen.correction,Screen.correction,Screen.correction,mul_add,add_mul,smul_add]
    map_smul' := by
      intro c d
      rw [Screen.correction,Screen.correction,mul_smul_comm,smul_mul_assoc,smul_comm]
      rfl
    cont := by unfold Screen.correction; fun_prop }
  (Z.restrictScalars ℝ).comp (((torusMultiplicationCLM (L := 1)).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLeftContinuousCompact UnitTorus))

def update (s : Gauge W φ m B A) (j : ℕ) :=
  insertCLM q.setup.M (s.grid.t (j+1)) (Screen.CutHeat.operator
    (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1))))

namespace Room
variable (h : s.Room w)

theorem evolve (j : ℕ) (z : ℕ → Ω) :
    s.potentialAt (j+1) w z = s.potentialAt j w z + s.update j (h.mask j z) := by
  let f := m.rule W s.grid h.symbol ⌊A⌋₊
  let hn := s.rolling_good.2.1.1
  rw [h.potential,h.potential]
  change ((f.flow s.grid hn h.source).layer h.source (j+1)).start.V (restore W z) = _
  let b := ((f.flow s.grid hn h.source).layer h.source j).start
  let T := Screen.CutHeat.operator (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos hn))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1)))
  change _ = b.V (restore W z) + Screen.correction q.setup.M (s.grid.t (j+1)) T
    (Screen.multiplication (f.m j b (restore W z)))
  rw [← f.change s.grid hn h.source j (restore W z)]
  rfl

def velocity (v : Input) (z : ℕ → Ω) (D : UnitTorusOperator) : ℕ → UnitTorusOperator
  | 0 => D
  | j+1 => let d := velocity v z D j
           d + s.update j (h.maskRate j z v d)

end Room

variable (h : s.Room w) (z : ℕ → Ω)

private theorem add_update {a b : ℕ → UnitTorusOperator} {D V : UnitTorusOperator}
    {f g : ℕ → C(UnitTorus,ℝ)} {x y : C(UnitTorus,ℝ)}
    (hh : Chord θ a b V D) (hc : Chord θ f g x y)
    (T : C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator) :
    Chord θ (fun n => a n+T (f n)) (fun n => b n+T (g n)) (V+T x) (D+T y) := by
  refine ⟨hh.ne,hh.fst.add ((T.continuous.tendsto _).comp hc.fst),
    hh.snd.add ((T.continuous.tendsto _).comp hc.snd),?_⟩
  apply (hh.vel.add ((T.continuous.tendsto _).comp hc.vel)).congr
  intro n
  rw [Function.comp_apply,map_smul,map_sub,add_sub_add_comm (a n),smul_add]

theorem velocity_chord (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun n => s.potentialAt 0 (b n) z)
      (s.potentialAt 0 w z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.Clean i z) :
    Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) (h.velocity v z D j) := by
  induction j with
  | zero => exact cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hm := mask_chord h hj z ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [Room.velocity,h.evolve]
    simp_rw [fun n => (ha n).evolve k z,fun n => (hb n).evolve k z]
    exact add_update hh hm _

end Gauge
end Critical.Shield.Method.Vary
