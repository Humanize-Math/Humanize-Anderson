import Critical.ClockQuadratureError
import Critical.ClockProfileIntegratedTests

/-! The two-point spectrum, with the remaining kinetic and cubic tests on the physical strip. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



variable {N c : ℝ}



open TwoLoop.Quadrature TwoLoop.Physical.Backward

theorem spectrum_time (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ {c : ℝ}, N = c^16 → Real.exp (-2*β*N) ≤ 1/c^112 := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7:ℝ) (2*β) (by positivity)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (0:ℝ)] with N h hN
  intro c hc
  rw [show c^112 = N^7 by rw [hc,← pow_mul],le_div_iff₀ (by positivity),mul_comm]
  change N^(7:ℝ)*Real.exp (-(2*β)*N) < 1 at h
  rw [show (7:ℝ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast] at h
  simp only [neg_mul] at h ⊢
  exact h.le

theorem spectrum_at (he : Real.exp (-2*β*N) ≤ 1/c^112) (hn : N ≤ b.p.N) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    radiusTime t ≤ 1/c^112 := by
  have hu := (OffBall.Source.interval m r hj ht).2.trans
    (b.p.r.increasing (Nat.succ_le_of_lt ((hj.trans r.prior).trans_lt b.inside)) le_rfl)
  rw [b.p.r.stop] at hu
  exact hu.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hn (by linarith only [q.setup.beta] : -2*β ≤ 0))).trans he)

def Spectrum {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧
  ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    t ∈ Icc (p.time 0) p.u →
    let a := TwoLoop.Physical.B r j G t
    let z := T r j G t/a
    let E := TwoLoop.Profile.price a p.ω p.l p.u t
    |TwoLoop.Physical.J r j G t - (16*κ+a*TwoLoop.Profile.third κ z)| ≤ C*E ∧
    |U r j G t - a*TwoLoop.Profile.joined κ z| ≤ C*E ∧
    ProfileBound r j G t (C/320*envelope (N^(1/16:ℝ)) p.ω p.l p.u t)

theorem PeelControl.spectrum (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        Spectrum p → Interior p := by
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    spectrum_time q.setup.beta,eventually_gt_atTop (0:ℝ)] with N hp hr ht hN
  obtain ⟨c,hc,hn,_,hd⟩ := hp
  intro b hl hu hM hv C D K δ G r p hC hk ha hs hG hf
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hroot : N^(1/16:ℝ) = c := by
    rw [hn,← Real.rpow_natCast_mul (zero_le_one.trans hc₀)]
    norm_num
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hjac' : Real.sqrt G.det ≤ 2 := by linarith only [hg]
  refine ⟨hf.1,?_⟩
  intro j hj t hx hxx
  obtain ⟨h₁,h₂,h₃⟩ := hf.2 j hj t hx hxx
  rw [hroot] at h₃ ⊢
  refine ⟨h₁,h₂,?_⟩
  have hvalid : Valid r j := by
    obtain ⟨Q,hQ,hk,ha⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ hj t hx
  obtain ⟨hb₀,hb₁,hb₂⟩ := running_bounds hN hl hu hc' hk hjac hjac' hy hy'
  have hb' := power_ranges hc₀ hn (control_power p.ctrl p.unit p.reserve hc₀ hn) hb₁ hb₂
  have hh := hd b hl hv r j hj t hx
  exact density_error hvalid hx ha p.jacobian hG hs hc hC p.rate (spectrum_at (ht hn) hM hj hx)
    hb₀ hb'.1 (trace_size p.jacobian p.cube hh he hj hx)
    (shift_size (even_mode he hj hx) hh) h₃

end Critical.Shield.Method

