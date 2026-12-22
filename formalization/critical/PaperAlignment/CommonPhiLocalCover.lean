import FixedMass.ScreeningPeriodicGrid
import PaperAlignment.CommonPhiInitialIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

local notation "X" => Coordinates 4
variable {R ε : ℝ}

def left (x : UnitTorus) (R ε : ℝ) : X :=
  fun i => torusRepresentative4 1 x i - R*ε

theorem cover (hR : 0 ≤ R) (he : 0 < ε) {x y : UnitTorus} (hy : dist y x ≤ R*ε) :
    ∃ k : Fin 4 → Fin ⌈2*R+1⌉₊, ∃ z ∈ noiseCell4
      (fun i => left x R ε i + ε * (k i : ℕ)) ε, torusProjection4 1 z = y := by
  obtain ⟨a,b,ha,hb,hc⟩ := exists_balanced_unitTorus_lift x y
  let z := b-a+torusRepresentative4 1 x
  have hz : torusProjection4 1 z = y := by
    funext j
    change ((b j - a j + torusRepresentative4 1 x j : ℝ) : AddCircle (1:ℝ)) = y j
    rw [AddCircle.coe_add,AddCircle.coe_sub,
      show (a j : AddCircle (1:ℝ)) = x j from congrFun ha j,
      show (b j : AddCircle (1:ℝ)) = y j from congrFun hb j,
      show (torusRepresentative4 1 x j : AddCircle (1:ℝ)) = x j from
        congrFun (torusProjection4_representative 1 x) j]
    abel
  have hp : 0 < (2*R+1)*ε := by positivity
  have hm : z-left x R ε ∈ periodCell ((2*R+1)*ε) := by
    rw [periodCell_eq_pi hp]
    refine mem_pi.mpr fun j _ => ?_
    have hj := (norm_le_pi_norm (b-a) j).trans (hc.trans hy)
    rw [Real.norm_eq_abs,Pi.sub_apply] at hj
    change b j - a j + torusRepresentative4 1 x j -
      (torusRepresentative4 1 x j - R*ε) ∈ Ico 0 ((2*R+1)*ε)
    rw [abs_le] at hj
    constructor <;> linarith only [hj.1,hj.2,he]
  have hk := exists_mem_noiseCell4_period he hp _ hm
  rw [mul_div_cancel_right₀ _ he.ne'] at hk
  obtain ⟨k,hk⟩ := hk
  refine ⟨k,z,mem_pi.mpr (fun i _ => ?_),hz⟩
  have hi : z i - left x R ε i ∈ Ico (ε*(k i:ℕ)) (ε*(k i:ℕ)+ε) :=
    mem_pi.mp hk i (mem_univ i)
  change z i ∈ Ico (left x R ε i + ε*(k i:ℕ)) (left x R ε i + ε*(k i:ℕ)+ε)
  constructor <;> linarith only [hi.1,hi.2]

theorem count (hR : 0 ≤ R) :
    (Fintype.card (Fin 4 → Fin ⌈2*R+1⌉₊) : ℝ) ≤ (2*R+2)^4 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have hc : (⌈2*R+1⌉₊ : ℝ) ≤ 2*R+2 := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*R+1 by positivity)]
  exact pow_le_pow_left₀ (by positivity) hc 4

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
