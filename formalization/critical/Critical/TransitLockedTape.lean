import Critical.TransitLockedLayers
import Critical.AnnulusFrozenTape

noncomputable section
namespace Critical.Shield.Locked
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitLockedTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 400000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
local notation "δ₀" => 10*s.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)


open Method

local instance transitLockedTapeMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitLockedTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def guardedReplay (a : HeatSymbol) (j : ℕ) (n : ℝ) : Rule (Tape j) :=
  m.replay r a j n

variable (i : Cutoff) (B c : ℝ) (d : Kinetic) (hn : 0 < n) (j : ℕ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
  (hp : Principal d) (good : s.Good N n) (hc : ∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8)
include fit hg hp good hc

theorem replay_mask (k : ℕ) (hk : k < r.k) :
    let a := matrixHeat G hG
    let f := m.rawReplay r (symbol s a) j n
    let e := (f.flow r hn (base i B c d j)).before (base i B c d j) k
    f.m k e = (guardedReplay m r a j n).m k e := by
  intro a f e
  funext z
  ext x
  let η := jitter r j n k
  let hw := Real.sqrt_pos.mpr (r.pos (k+1))
  have hg' := (Frozen.replay_gap m r i B c d hn j hG fit hg hp good z (hc z) k hk).1
  change ψ ((m.rawTest r (symbol s a) n k e).smooth m.d hw z x + j₀ (η z x)) =
    ψ ((Frozen.test m r a n k e).smooth m.d hw z x + j₀ (η z x))
  simp only [Choice.smooth,Frozen.clean m r a k e z hg',symbol]

theorem replay_prefix (k : ℕ) (hk : k ≤ r.k) :
    let a := matrixHeat G hG
    let e := base i B c d j
    Frozen.rawStart m r i B c d hn j (symbol s a) k =
      (((guardedReplay m r a j n).flow r hn e).layer e k).start := by
  intro a e
  exact Frozen.coincide r (m.rawReplay r (symbol s a) j n) (guardedReplay m r a j n) hn e
    (replay_mask m r i B c d hn j hG fit hg hp good hc) k hk

theorem replay_branches (k : ℕ) (hk : k < r.k) :
    let a := matrixHeat G hG
    let e := base i B c d j
    let f := m.rawReplay r (symbol s a) j n
    let g := guardedReplay m r a j n
    (f.flow r hn e).before e k = (g.flow r hn e).before e k ∧
    (f.paint r hn e).m k = (g.paint r hn e).m k := by
  intro a e f g
  exact layers_eq r f g hn e (replay_mask m r i B c d hn j hG fit hg hp good hc) k hk


end Critical.Shield.Locked
