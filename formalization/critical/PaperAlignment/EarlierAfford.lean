import PaperAlignment.EarlierModulus
import Critical.AnnulusEvenCap
import Critical.AnnulusBallWidth

/-! All fixed moments of the two-sample initial comparison cost. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

variable {γ η J L' d : ℝ} {T : Op}


open Tangent.Even
variable {μ : Measure Ω} {Y : Ω → ℝ} {n : ℕ}

theorem initialCost_moment {V M : ℝ} (hb : 0 < β) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hn : 0 < n) (hy : Bound μ n Y M)
    [IsProbabilityMeasure μ] :
    Bound μ n (fun z => initialCost β C V J (Y z)) (initialCost β C V J M) := by
  let c := (2*Reading.pulseCost/β+C)*C
  let t := 8*(β+V+1)
  have hc : 0 ≤ c := by have := Reading.pulseCost_nn;unfold c;positivity
  have ht : 0 ≤ t := by unfold t;positivity
  have hp := ((Bound.constant (le_of_eq (Real.norm_of_nonneg ht))).add hy hn.ne').scale
    (c*(2*V+2*J)/β)
  have hh := hp.add (hy.scale (C^2)) hn.ne'
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ c*(2*V+2*J)/β),
    Real.norm_of_nonneg (sq_nonneg _)] at hh
  have he (x : ℝ) : initialCost β C V J x = c*(2*V+2*J)/β*(t+x)+C^2*x := by
    unfold initialCost c t
    ring
  simp only [he]
  exact hh

theorem initialCost_pair {V M T : ℝ} (hb : 0 < β) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hn : 0 < n) (hy : Bound μ n Y M)
    {ν : Measure (Ω × Ω)} [IsProbabilityMeasure ν]
    (hp : MeasurePreserving Prod.fst ν μ) (hq : MeasurePreserving Prod.snd ν μ)
    (hT : 0 ≤ T) :
    Bound ν n (fun z => initialCost β C V J (T*(Y z.1+Y z.2))) (initialCost β C V J (T*(M+M))) := by
  have hh := ((hy.lift _ hp).add (hy.lift _ hq) hn.ne').scale T
  rw [Real.norm_of_nonneg hT] at hh
  exact initialCost_moment hb hC hV hJ hn hh

end Critical.Shield.Method.Vary.Gauge.Board