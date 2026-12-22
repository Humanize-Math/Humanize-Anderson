import Critical.SeedMesh
import Critical.SeedPrincipal

/-! Recursion of the screened Hamiltonian. At each radius the
Bernoulli variable affects just this layer. Only the full insertion
is passed to the next radius. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

structure Dose (Z : Type) [MeasurableSpace Z] (n : ℕ) (t : ℝ) where
  χ : UnitTorus × UnitTorus → ℝ
  measurable : Measurable χ
  range : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1
  inner : ∀ x y, dist x y ≤ Real.sqrt t/20 → χ (x,y) = 1
  outer : ∀ x y, Real.sqrt t/10 ≤ dist x y → χ (x,y) = 0
  K : Cells.Mask n → Z → Operator
  mask : ∀ x ω, Screen.Mask (K x ω)
  empty : ∀ ω, K (fun _ => false) ω = 0
  meas : ∀ x u, Measurable (fun ω => K x ω u)

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}

structure Flow (Z : Type) [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
    (r : Mesh s N τ) (n : ℝ) where
  hn : 0 < n
  cells : ℕ → ℕ
  dose : ∀ j, Dose Z (cells j) (r.t (j+1))

namespace Flow
variable {r : Mesh s N τ} {n : ℝ} (f : Flow Z r n)

def atStep (j : ℕ) (d : Sample Z) : CutLayer Z (f.cells j) where
  start := d
  M := s.M
  t := r.t (j+1)
  σ := r.t (j+1)/n^2
  amplitude := s.nonneg
  time := r.pos _
  pos := div_pos (r.pos _) (sq_pos_of_pos f.hn)
  χ := (f.dose j).χ
  measurable := (f.dose j).measurable
  range := (f.dose j).range
  K := (f.dose j).K
  mask := (f.dose j).mask
  empty := (f.dose j).empty
  meas := (f.dose j).meas

variable (d : Sample Z)

def before : ℕ → Sample Z
  | 0 => d
  | j+1 => (f.atStep j (before j)).sample (fun _ => true)

def layer (j : ℕ) := f.atStep j (f.before d j)

theorem start : (f.layer d 0).start = d := rfl
theorem next (j : ℕ) : (f.layer d (j+1)).start =
    (f.layer d j).sample (fun _ => true) := rfl
theorem time (j : ℕ) : layerTime (f.layer d) τ j = r.t j := by
  cases j with
  | zero => exact r.start.symm
  | succ => rfl

theorem budget :
    1/8 + τ * (∑ j ∈ Finset.range r.k, 4*(f.layer d j).M/(f.layer d j).t) ≤ s.potential := by
  have ht := r.pos 0
  rw [r.start] at ht
  apply Run.geometric ht s.nonneg s.ratio (fun _ _ => le_rfl)
    (fun j hj => r.first (j+1) hj) _ le_rfl
  intro j hj
  rw [time]
  exact (r.full j hj).le

def Geometry (ω : Z) (a : RealAxis.HeatSymbol) : Prop :=
  ∀ j < r.k, Nonempty (Screen.Boxes ((f.layer d j).full ω) a
    (Screen.form ((f.layer d j).start.A ω)) (10*s.δ))

def run (ω : Z) {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (hp : Principal d.ref) (hc : τ*‖d.V ω‖ ≤ 1/8)
    (hg : s.Good N n) (hb : f.Geometry d ω (matrixHeat G hG)) :
    Run (f.layer d) ω r.k (Real.exp (2*β*N)) s.δ s.potential where
  τ := τ
  time := (r.pos 0).trans_eq r.start
  a := matrixHeat G hG
  positive := mul_pos (by norm_num) s.pos
  small := s.small
  reference := hG.upper
  principal := hp
  clipped := hc
  join _ _ := rfl
  amplitude _ _ := s.amp
  times j hj := by rw [time]; exact r.drift j hj
  unit j hj := by rw [time]; exact r.unit j hj
  n := n
  large := hg.2.1
  error := hg.2.2
  heatTime _ _ := rfl
  inner j _ := (f.dose j).inner
  outer j _ := (f.dose j).outer
  geometry := hb
  final := by
    rw [time,r.stop]
    exact (endpoint s.beta (by linarith only [hg.1.2.1] : 0 < N) s.small).2
  fixed _ _ := rfl
  budget := f.budget d

end Flow
end Critical.Seed
