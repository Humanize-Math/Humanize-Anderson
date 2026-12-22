import Critical.FastClose

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 400000

variable {N W D C J δ K ε r b v : ℝ} {a L : Kinetic} {x y u w : Fast} {p : Path}

open GridLine
variable {β D₀ M t : ℝ} {j k i : ℕ} {l z : Record.Box}

/-- Microscopic covariance before clipping and self-interactions. -/
def bare (N : ℝ) (j : ℕ) (l z : Record.Box) (k i : ℕ) (u : ℝ) : Fast :=
  (N*(couplingAt j l z (segmentAt k i u))^2,matrix l z (segmentAt k i u))

theorem bare_smooth (N : ℝ) (e : Ends β D₀ j l z) (m : Window D₀ M (scale j))
    (hb : β ≤ 1) (hi : i < k) (ht : t ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (bare N j l z k i) t := by
  have hh := (e.coupling_smooth m hb (segment_mem hi (Ioo_subset_Icc_self ht))).1
  have hh' : DifferentiableAt ℝ (fun s => couplingAt j l z (segmentAt k i s)) t :=
    (hh.differentiableAt le_rfl).comp t (segment_derivative k i t).differentiableAt
  have hg : HasDerivAt (fun s => matrix l z (segmentAt k i s))
      (part k • (z.coordinates-l.coordinates)) t :=
    ((segment_derivative k i t).smul_const _).const_add _
  exact ((hh'.pow 2).const_mul N).prodMk hg.differentiableAt

theorem bare_clock (hn : 0 < N) (j : ℕ) (l z : Record.Box) (k i : ℕ) (t : ℝ) :
    N • coordinates (bare N j l z k i t) =
      Secant.normalize N (Trajectory.Body.clock (curve j l z (segmentAt k i t,0)))
        (kinetic (curve j l z (segmentAt k i t,0))) := by
  refine Prod.ext ?_ rfl
  rw [bare,measured_clock hn]
  change 2*Real.pi^2*root (matrix l z (segmentAt k i t))/(couplingAt j l z (segmentAt k i t))^2 =
    2*Real.pi^2/(couplingAt j l z (segmentAt k i t))^2 * root (matrix l z (segmentAt k i t))
  ring

theorem bare_response (hn : 0 < N) (hd : 0 < D)
    (e : Ends β D₀ j l z) (m : Window D₀ M (scale j))
    (hb : β ≤ 1) (hi : i < k) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : bare N j l z k i t ∈ box D) :
    N • tangent (bare N j l z k i t) (deriv (bare N j l z k i) t) =
      part k • Secant.normalize N (Record.Box.clock j z - Record.Box.clock j l)
        (z.coordinates-l.coordinates) := by
  have he := ((smooth hd hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (bare_smooth N e m hb hi ht).hasDerivAt
  refine (he.const_smul N).unique ?_
  exact (fast_derivative N j l z k i (fun _ => 0) t ht hi e m hb).congr_of_eventuallyEq
    (Eventually.of_forall (bare_clock hn j l z k i))

end Critical.LinearFlow.Meter

