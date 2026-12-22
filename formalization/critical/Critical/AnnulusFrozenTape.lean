import Critical.AnnulusFrozenPure
import Critical.LocalUpperPhysical

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)

open Method
variable (i : Cutoff) (B c : ℝ) (d : Kinetic) (hn : 0 < n) (j : ℕ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

def rawStart (a : HeatSymbol) (k : ℕ) :=
  (((m.rawReplay r a j n).flow r hn (base i B c d j)).layer (base i B c d j) k).start

theorem fixed_replay :
    m.replay r (fixed (hd₀) s.small) j n = m.rawReplay r (fixed (hd₀) s.small) j n := by
  unfold Method.replay Method.rawReplay
  congr 1
  funext k b z
  ext x
  simp only [Choice.mask,ContinuousMap.coe_mk,Choice.smooth,fixed_choice]

theorem fixed_start (k : ℕ) :
    m.startAt i r B c d (fixed (hd₀) s.small) hn j k =
    rawStart m r i B c d hn j (fixed (hd₀) s.small) k := by
  unfold Method.startAt rawStart
  rw [fixed_replay]

theorem replay_geometry (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (u : Tape j) :
    let a := pick (hd₀) s.small (matrixHeat G hG)
    let e := base i B c d j
    ((m.rawReplay r a j n).flow r hn e).Geometry e u (matrixHeat G hG) := by
  intro a e
  exact pure_geometry m r hG hn e (m.rawReplay r a j n) (jitter r j n) (fun _ _ => rfl)
    fit hg (base_commutes i B c d j) u

theorem replay_gap (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Principal d) (good : s.Good N n) (u : Tape j)
    (hc : τ*‖(base i B c d j).V u‖ ≤ 1/8) (k : ℕ) (hk : k < r.k) :
    let a := matrixHeat G hG
    let p := pick (hd₀) s.small a
    let X := Screen.form ((rawStart m r i B c d hn j p k).A u)
    Screen.Lower a X (r.t (k+1)) (δ₀) ∧ Screen.Lower p X (r.t (k+1)) (δ₀) := by
  intro a p X
  let e := base i B c d j
  let f := (m.rawReplay r p j n).flow r hn e
  let z := f.run e u hp hc good (replay_geometry m r i B c d hn j hG fit hg u)
  have he : z.t k = r.t k := f.time e k
  have hh : Screen.Lower a X (r.t (k+1)) (δ₀) :=
    z.evolution.at_radius hk.le (he.le.trans (r.step k hk).1)
      (by rw [he]; exact (r.drift k hk).2)
  exact ⟨hh,(above (hd₀) s.small a).lower (r.pos _) hh⟩

end Critical.Shield.Frozen

