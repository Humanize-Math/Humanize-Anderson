import Critical.AlarmSquare
import Critical.AlarmSobolev

/-! Compactness inputs on deterministic realizations. Only convergence
of pairings with tests is requested, together with the marked second
moment of the inverse on the moving test. Norm recovery and exclusion
of both alarm alternatives are conclusions. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

structure Window where
  a : RealAxis.HeatSymbol
  A : Hamiltonian
  t : ℝ
  pos : 0 < t
  z : UnitTorus
  probes : Probes
  radius : ℝ
  width : ℝ

structure High (b : Window) (H : ℝ) where
  y : UnitTorus
  near : dist y b.z ≤ 2*Real.sqrt b.t
  i : Fin b.probes.m
  high : H < Local.reading b.a b.A b.t (testing b.radius y) (b.probes.p i y)

structure Ray (b : Window) (δ : ℝ) where
  y : UnitTorus
  near : dist y b.z ≤ 2*Real.sqrt b.t
  low : Low b.a b.A b.t δ (testing b.width y)

variable {h : EuclideanRealL2} {b : ℕ → Window} {H δ J : ℝ}

structure ProbeLimit (h : EuclideanRealL2) {b : ℕ → Window} {H : ℝ}
    (p : ∀ n, High (b n) H) (δ : ℝ) where
  stage : ∀ n, Stage (b n).a (b n).A (b n).t δ
  f : EuclideanRealL2
  u : EuclideanRealL2
  C : RealOp
  unit : ‖f‖ ≤ 1
  energy : Energy h u f C
  pos : 0 ≤ ⟪u,C u⟫_ℝ
  free : ‖u‖^2 ≤ energy.K + ⟪u,C u⟫_ℝ
  limit : Tendsto (fun n =>
    let g := (b n).probes.p (p n).i (p n).y
    (⟪g,(stage n).R g⟫_ℂ).re/(b n).t) atTop (𝓝 ⟪f,u⟫_ℝ)

theorem ProbeLimit.exclude {p : ∀ n, High (b n) H} (q : ProbeLimit h p δ)
    (hs : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq) (hd : 0 < δ) (hH : 100 < H) : False := by
  have he : H ≤ ⟪q.f,q.u⟫_ℝ := ge_of_tendsto q.limit (.of_forall fun n =>
    (p n).high.le.trans ((q.stage n).compression hd _ _))
  have hm := he.trans (q.energy.probe hs q.pos q.free)
  nlinarith only [hm,hH,q.unit,norm_nonneg q.f]

/-- Earlier screened sample.  The order of the unscreened forms is
the only comparison used between the two times. -/
structure Earlier (b : Window) (δ : ℝ) where
  s : ℝ
  A : Hamiltonian
  stage : Stage b.a A s δ
  before : ∀ u, Screen.form A u ≤ Screen.form b.A u

structure Passage (h : EuclideanRealL2) {b : ℕ → Window} {δ : ℝ}
    (p : ∀ n, Ray (b n) δ) (J : ℝ) where
  model : Comparison h
  e : EuclideanRealL2
  earlier : ℕ → ∀ n, Earlier (b n) δ
  scale : ℕ → ℝ
  radius : ∀ j, Tendsto (fun n => (earlier j n).s/(b n).t) atTop (𝓝 (scale j))
  small : Tendsto scale atTop (𝓝 0)
  lift : ℕ → EuclideanRealL2 → UnitTorusL2
  vectors : ∀ φ, Tendsto (fun n => (⟪lift n φ,((p n).low.u:UnitTorusL2)⟫_ℂ).re)
    atTop (𝓝 ⟪e,φ⟫_ℝ)
  inverses : ∀ j φ, Tendsto (fun n =>
    (⟪lift n φ,(earlier j n).stage.response (b n).t (lift n φ)⟫_ℂ).re)
    atTop (𝓝 ⟪φ,model.R j φ⟫_ℝ)
  kernels : ∀ j, Tendsto (fun n =>
    let u : UnitTorusL2 := (p n).low.u
    (b n).t * (⟪(Screen.corr (b n).a (earlier j n).s - Screen.corr (b n).a (b n).t) u,u⟫_ℂ).re)
    atTop (𝓝 ⟪e,(model.C j - model.D) e⟫_ℝ)
  μ : ℝ
  coefficient : μ ≤ J
  marked : Tendsto (fun a : ℕ × ℕ =>
    ‖(earlier a.1 a.2).stage.response (b a.2).t (lift a.2 (model.C a.1 e))‖^2)
      rareIteratedLimit (𝓝 (μ*‖e‖^2))

namespace Passage
variable {p : ∀ n, Ray (b n) δ} (q : Passage h p J)

theorem test (j : ℕ) (φ : EuclideanRealL2) :
    Tendsto (fun n => (q.earlier j n).stage.test (b n).t (p n).low.u (q.lift n φ)) atTop
      (𝓝 (2*⟪q.e,φ⟫_ℝ - ⟪φ,q.model.R j φ⟫_ℝ -
        ⟪q.e,(q.model.C j-q.model.D) q.e⟫_ℝ)) :=
  (((q.vectors φ).const_mul 2).sub (q.inverses j φ)).sub (q.kernels j)

include q in
theorem exclude (hs : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq)
    (hd : 0 < δ) (hJ : 6*δ*J < 1/100) : False := by
  let v := q.model
  refine rare_normalizedRayleigh_contradiction_of_centered_squares (H := fun _ => UnitTorusL2)
    v.C v.R v.R v.D q.e (fun n => ((p n).low.u : UnitTorusL2))
    (fun j n => (q.earlier j n).stage.response (b n).t (q.lift n (v.C j q.e)))
    (fun j n => (q.earlier j n).s/(b n).t) q.scale
    (fun j n => div_pos (q.earlier j n).stage.pos (b n).pos) q.radius q.small
    (fun j n => (q.earlier j n).stage.test (b n).t (p n).low.u (q.lift n (v.C j q.e)))
    (fun j => q.test j (v.C j q.e)) (by norm_num) hd q.coefficient hJ
    (fun n => (p n).low.unit) q.marked ?_ ?_ v.corr_symm v.final_symm v.corr_pos
    v.final_pos v.increase (fun _ _ => le_rfl) (v.form hs) (v.form_corr hs)
  · intro φ
    refine le_of_tendsto (q.test 0 φ) (.of_forall fun n => ?_)
    let d := q.earlier 0 n
    exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg hd.le
      (div_pos d.stage.pos (b n).pos).le) (sq_nonneg _))).trans
      (d.stage.retain (b n).pos (p n).low d.before (q.lift n φ))
  · intro j
    exact .of_forall fun n => (q.earlier j n).stage.retain (b n).pos
      (p n).low (q.earlier j n).before _

end Passage
end Critical.Shield.Alarm

