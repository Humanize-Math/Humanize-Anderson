import Critical.TransitHeatHistory
import Critical.OriginMassPrior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTrustInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


private theorem same_centers {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (he : t = u)
    (a : Fin (Seed.cover (Real.sqrt_pos.mpr ht)).some.n) :
    ∃ b, (Seed.cover (Real.sqrt_pos.mpr ht)).some.center a =
      (Seed.cover (Real.sqrt_pos.mpr hu)).some.center b := by
  subst u
  exact ⟨a,rfl⟩

private theorem matching_trust {a b : Course (Space Ω) m}
    (h : Sync a b) (hx : a.x = b.x) {k : ℕ}
    (ht : ∀ l ≤ k, a.r.t l = b.r.t l)
    (hb : priorSafe b P k) : priorSafe a P k := by
  intro j hj i
  obtain ⟨u,hu⟩ := same_centers (a.r.pos (j+1)) (b.r.pos _) (ht (j+1) hj) i
  change (a.r.tiles j).center i = (b.r.tiles j).center u at hu
  have he : (a.site j i).relaxed = (b.site j u).relaxed := by
    simp only [Alarm.Site.relaxed,Course.site]
    rw [hu,ht (j+1) hj,h.input,h.symbol,h.phase j (fun l hl => ht l (hl.trans hj.le))]
  rw [he,h.input,hx,ht (j+1) hj,h.start]
  exact hb j hj u

theorem Room.rolling_safe (h : s.Room w) {y : ℝ} (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) {k : ℕ} (hk : k ≤ s.grid.firstFace y)
    (his : priorSafe (g.sample w.2.1) P k) :
    priorSafe (s.fixedCourse h.pos w.2.1) P k := by
  have hs : Sync (s.fixedCourse h.pos w.2.1) (g.sample w.2.1) := by
    rw [s.fixed_rolling hl]
    exact s.rolling_sync g w.2.1 hl hf
  have ht := (same_faces s p g hf hy).2.2
  exact matching_trust hs rfl (fun l hl => ht _ (hl.trans hk)) his

theorem Room.rolling_active (h : s.Room w) {y : ℝ} (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hp : w ∈ Plate β J A) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hy : y ≤ -β*(-w.1)) {k : ℕ} (hk : k ≤ s.grid.firstFace y)
    (his : priorSafe (g.sample w.2.1) P k) :
    h.Activation k (Real.exp (-β*A)) :=
  h.earlier_safe hp (by linarith only [s.large]) ht hf (hk.trans p.bound)
    (h.rolling_safe p g hp.1 hf hy hk his)


end Gauge
end Critical.Shield.Method.Vary
