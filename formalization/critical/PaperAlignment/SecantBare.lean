import PaperAlignment.SecantGrid
import PaperAlignment.SecantSmooth
import Critical.FastBare

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 480000
open GridLine
variable {N β D D₀ M t L : ℝ} {k i : ℕ} {l z : Trajectory.Body}

/-- Microscopic covariance before clipping and self-interactions. -/
def chordBare (N : ℝ) (l z : Trajectory.Body) (k i : ℕ) (u : ℝ) : Fast :=
  (N*(Chord.couplingAt l z (segmentAt k i u))^2,Chord.mat l z (segmentAt k i u))

theorem chordBare_smooth (N : ℝ) (e : Chord.Ends β D₀ L l z) (m : Window D₀ M L)
    (hb : β ≤ 1) (hi : i < k) (ht : t ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (chordBare N l z k i) t := by
  have hh := (e.coupling_smooth m hb (segment_mem hi (Ioo_subset_Icc_self ht))).1
  have hh' : DifferentiableAt ℝ (fun s => Chord.couplingAt l z (segmentAt k i s)) t :=
    (hh.differentiableAt le_rfl).comp t (segment_derivative k i t).differentiableAt
  have hg : HasDerivAt (fun s => Chord.mat l z (segmentAt k i s))
      (part k • (kinetic z-kinetic l)) t :=
    ((segment_derivative k i t).smul_const _).const_add _
  exact ((hh'.pow 2).const_mul N).prodMk hg.differentiableAt

theorem chordBare_clock (hn : 0 < N) (l z : Trajectory.Body) (k i : ℕ) (t : ℝ) :
    N • coordinates (chordBare N l z k i t) =
      Secant.normalize N (Trajectory.Body.clock (Chord.atMass l z (segmentAt k i t,0)))
        (kinetic (Chord.atMass l z (segmentAt k i t,0))) := by
  refine Prod.ext ?_ rfl
  rw [chordBare,measured_clock hn]
  change 2*Real.pi^2*root (Chord.mat l z (segmentAt k i t))/(Chord.couplingAt l z (segmentAt k i t))^2 =
    2*Real.pi^2/(Chord.couplingAt l z (segmentAt k i t))^2 * root (Chord.mat l z (segmentAt k i t))
  ring

theorem chordBare_response (hn : 0 < N) (hd : 0 < D)
    (e : Chord.Ends β D₀ L l z) (m : Window D₀ M L)
    (hb : β ≤ 1) (hi : i < k) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : chordBare N l z k i t ∈ box D) :
    N • tangent (chordBare N l z k i t) (deriv (chordBare N l z k i) t) =
      part k • Secant.normalize N (Trajectory.Body.clock z - Trajectory.Body.clock l)
        (kinetic z-kinetic l) := by
  have he := ((smooth hd hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (chordBare_smooth N e m hb hi ht).hasDerivAt
  refine (he.const_smul N).unique ?_
  exact (chord_derivative N l z k i (fun _ => 0) t ht hi e m hb).congr_of_eventuallyEq
    (Eventually.of_forall (chordBare_clock hn l z k i))


end Critical.LinearFlow.Meter
