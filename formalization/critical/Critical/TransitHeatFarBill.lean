import Critical.TransitHeatFarEdge
import Critical.TransitHeatTileMoment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)
namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j+1 < s.grid.k) (hy : y ∈ s.grid.arc (j+1))
    (hi : i < j) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans (Nat.lt_of_succ_lt hj))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))

variable {H a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


/-- The good estimate applies even on an activated patch, provided the two
centers are separated. Selection of the earlier step is postponed. -/
theorem far_bill {Q : ℝ} (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hv : ‖direction (reverseVelocity a w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    {off : ℕ → Prop} (hu : WindowResponse h U off)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe (j+1)))
    {d n : ℕ} (ht : t₀ ≤ A^d*t₁) (hw₁ : A*t₁ ≤ t₀) (hd : 0 ≤ D)
    (hm : (s.full_trial (lt_of_le_of_lt hi (Nat.lt_of_succ_lt hj))).blockNorm
      h a X (U i) ≤ ENNReal.ofReal D)
    (hs : ∀ l ∈ Finset.Ico i (j+1), off (l+1))
    (x : UnitTorus × UnitTorus) {η C ε : ℝ} (hArc : ArcWindow s (d+1) (2*n+3) η C ε)
    (hfar : 3*A^2*Real.sqrt (c₀).S < dist x.1 x.2) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    let T z := sandwich (c₀) z v.2.1 (Shot.combined h v U z (j+1))
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G (8*(A^(d+1+2))^7*gridPrice m 0 A D Q η (μ.real univ) (j+1) d) ∧
      ∀ᵐ z ∂μ, (∀ c, c = x.1 ∨ c = x.2 →
        h.Vacant z c (A^2*Real.sqrt t₀) (t₁/8) i (j+1)) → Shot.power (c₀) (T z) x ≤ G z := by
  intro v T
  have hj' := Nat.lt_of_succ_lt hj
  obtain ⟨Z,hZ,hz,hy'⟩ := h.window_cap ha hA hw hv hj.le (fun l hl => hu.size l (hl.trans hj.le))
  have hn := hZ.restrict (fun _ => sq_nonneg _) hμ
  let R := ((j+1+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A))
  have hm₀ : 0 ≤ R := by unfold R faceReserve; positivity
  have hq := ha.pos
  have hm₁ : 0 ≤ (Q^3)^14*R := by positivity
  have hμ' := hμ.trans (Measure.restrict_mono (h.heat_safe (Nat.le_succ j)) le_rfl)
  have hm' := hu.measured i (lt_of_le_of_lt hi hj') a X hx
  have hh := h.measured_face hj' hi hw hx (U := U) hμ' hm'
  have hb := window_norm hh hn (fun z => hy' z _ (hi.trans (Nat.lt_succ_self j)))
  have hb' := h.measured_rectangle hj' hi hw hx hμ' hm' hd hm x.1 x.2 ht
  let L z := t₀*Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1)))
    (h.faceKernel (hi.trans hj') v U z * Backheat.leg (x.2-x.1)) x.1 (24*(A^2*Real.sqrt t₀)))
  let M z := ‖h.faceKernel (hi.trans hj') v U z‖
  let t := Real.exp (-η*A)
  let F := 8*(A^(d+1+2))^7
  have hF : 0 ≤ F := by have := s.pos; unfold F; positivity
  have hp := Real.exp_pos (-η*A)
  have ht' : 0 ≤ t := hp.le
  let G z := F^2*(2^2*(L z^2+(t^2*M z^2+(2*t)^2*Z z^2)))
  have ha₀ := s.pos
  have hG := bill_scale (bill_scale (bill_add hb'
    (bill_add (bill_scale hb t) (bill_scale hn (2*t)) (by positivity) (by positivity))
      (by positivity) (by positivity)) 2) F
  refine ⟨G,fun z => by unfold G; positivity,hG.increase (by positivity) ?_,?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hF
    change 2*(_+(t*((Q^3)^14*R)+2*t*R)) ≤ 4*(2*((‖kinetic (0:State)‖*Real.sqrt (μ.real univ)+
      (576:ℝ)^4*A^(8+3*d)*(D*(μ.real univ)^(63/128:ℝ)))+(t*((Q^3)^14*R)+2*t*R)))
    rw [map_zero,norm_zero,zero_mul,zero_add]
    linarith only [show 0 ≤ A^(8+3*d)*(D*(μ.real univ)^(63/128:ℝ)) by positivity,
      show 0 ≤ t*((Q^3)^14*R) by positivity, show 0 ≤ t*R by positivity]
  have he := ae_mono hμ (Shot.Propagates.along h (hu.carry hj.le hs v))
  filter_upwards [he] with z hze
  intro hzc
  have h₀ : Backheat.reading (c₀) (T z) x ≤ F*(L z+t*(M z+2*Z z)) :=
    h.distant_edge hj hy hi z v (Shot.combined h v U z) hArc ht hw₁ x hfar hzc hze
      (fun l hl => hz z l (Finset.mem_Icc.mp hl).2)
  rw [← reading_sq]
  refine (pow_le_pow_left₀ (reading_nonneg _ _ _) h₀ 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg F)
  linarith only [sq_nonneg (L z - t*(M z+2*Z z)),
    sq_nonneg (t*(M z-2*Z z)),sq_nonneg (L z)]

end Room

end Gauge
end Critical.Shield.Method.Vary
