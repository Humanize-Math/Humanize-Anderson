import Critical.JointValue
import Critical.LocalUpperPhysical

/-! The physical mesh ends exactly at d². Applying the gap after the
last full insertion, then switching to the identity measurement matrix,
provides the real inverse in (calM) at every realization. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 210000

namespace Seed
variable {c : ℝ} (e : Schedule c) (j : ℕ) {τ n : ℝ}
    {s : Setup e.β} (r : Mesh s (scale j) τ)

theorem Mesh.read_time : r.t r.k = (e.d j)^2 := by
  rw [r.stop,Schedule.d,sq,← Real.exp_add]
  congr 1
  ring

theorem Flow.read_gap {Z : Type} [MeasurableSpace Z] (f : Flow Z r n)
    (b : Sample Z) {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (hp : Seed.Principal b.ref) (good : s.Good (scale j) n)
    (near : matrixCube G ((10*s.δ)/256))
    (ω : Z) (hc : τ * ‖b.V ω‖ ≤ 1/8) (hb : f.Geometry b ω (matrixHeat G hG)) :
    e.TerminalGap j ((f.layer b r.k).start.A ω) (10*s.δ) := by
  let z := f.run b ω hp hc good hb
  have ht : z.t r.k = (e.d j)^2 := (f.time b r.k).trans (r.read_time e j)
  have hl := z.evolution.at_radius (le_refl r.k) ht.le
    (by
      rw [ht]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (half_pos z.positive).le))
  have hh : Screen.Near z.a (10*s.δ) := matrixHeat_near hG z.positive near
  intro u
  have h := hh.half z.positive (by linarith only [z.small]) (sq_pos_of_pos (e.hd j))
    (u : UnitTorusL2) (q := Screen.form ((f.layer b r.k).start.A ω) u) (hl u)
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (e.hd j)),mul_comm _ ((e.d j)^2)] at h
  rw [inner_add_left,Complex.add_re]
  exact h

end Seed

namespace Shield.Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c₀ : ℝ} (e : Schedule c₀) (j : ℕ) {n L B : ℝ} {s : Setup e.β}
  (m : Method s) (i : Cutoff) (r : Mesh s (scale j) (micro L B i))
  (c : ℝ) (d : Kinetic) (hn : 0 < n) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem rawGap (hl : 0 ≤ L) (hb : 0 < B) (hm : |c-1| ≤ L/i.ε^2)
    (fit : Fits s (scale j) n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good (scale j) n)
    (near : matrixCube G ((10*s.δ)/256)) (ω : Space Ω) :
    e.TerminalGap j ((m.live W φ i r B c d (matrixHeat G hG) hn r.k).start.A ω) (10*s.δ) := by
  let a := matrixHeat G hG
  let b := base i B c d r.k
  let f := (m.replay r a r.k n).flow r hn b
  let u := m.data W φ i r r.k ω
  have he : (f.layer b r.k).start.A u =
      (m.live W φ i r B c d a hn r.k).start.A ω :=
    m.same_start W φ i r B c d a hn r.k r.k le_rfl ω
  rw [← he]
  exact f.read_gap e j r b hp good near u (base_clipped i B c d r.k hl hb hm u)
    (m.replay_geometry i r B c d hn r.k hG fit hg u)

theorem rawValue (hl : 0 ≤ L) (hb : 0 < B) (hm : |c-1| ≤ L/i.ε^2)
    (fit : Fits s (scale j) n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good (scale j) n)
    (near : matrixCube G ((10*s.δ)/256)) :
    let a := matrixHeat G hG
    let y := (m.live W φ i r B c d a hn r.k).start
    ∃ R : Space Ω → Operator, Measurable R ∧
      (∀ ω, IsDomainInverse (e.physicalOrigin j (y.A ω)) (R ω) ∧
        ‖R ω‖ ≤ (e.d j)^2/((10*s.δ)/2)) ∧
      Integrable (fun ω => (⟪zeroMode,R ω zeroMode⟫_ℂ).re) (supply P) ∧
      m.rawReading W φ i r B c d a hn e j =
        -((e.β*scale j)^(1/4:ℝ))*e.physicalMean j (supply P) R := by
  intro a y
  obtain ⟨R,hR,hi⟩ := e.physical_resolvent j y (δ := 10*s.δ) (mul_pos (by norm_num) s.pos)
    (m.rawGap W φ e j i r c d hn hG hl hb hm fit hg hp good near)
  exact ⟨R,hR,hi,Schedule.entry_integrable (supply P) hR (fun ω => (hi ω).2),
    m.rawReading_eq W φ i r B c d a hn e j R (fun ω => (hi ω).1)⟩

end Shield.Method
end Critical
