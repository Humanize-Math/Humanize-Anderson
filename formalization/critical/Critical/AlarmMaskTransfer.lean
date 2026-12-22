import Critical.AlarmMaskCells
import Critical.AlarmMaskTests

/-! The Green transfer bound holds along the actual pre-insertion
trajectory, simultaneously for all the preceding observation times. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

open Mass Method

theorem Course.Origin.prepared {p : Course (Space Ω) m}
    (h : p.Origin W φ L B) {k : ℕ} (hk : k < p.r.k) (z : Space Ω)
    {w : ℝ} (hw : 0 < w) (hl : p.r.t k ≤ w^2) :
    Decay.Prepared ((p.pre k).V z) w heatCost := by
  obtain ⟨_,i,c,_,G,hG,hn,r,fit,start,_,_,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let u := m.data W φ i r k z
  have he : (m.startAt i r B c d a hn k k).V u =
      (m.live W φ i r B c d a hn k).start.V z := by
    unfold u
    cases k with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ i r B c d a hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  have hc : Decay.Prepared ((m.startAt i r B c d a hn k k).V u) w heatCost :=
    tape_cost i m r B c d a hn k fit start.good k hk hw hl u
  rw [he] at hc
  intro ψ k g h₁
  exact hc g h₁

theorem Course.Origin.represent {p : Course (Space Ω) m} (h : p.Origin W φ L B) (k : ℕ) :
    ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)),
      (p.pre k).ref = matrixKinetic G hG ∧ p.a = matrixHeat G hG := by
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  exact ⟨G,hG,(m.rule W r a ⌊i.length⌋₊).principal r hn d k,rfl⟩

private theorem comm_bound {δ κ w : ℝ} (hk : Slope δ κ) (hd : 0 < δ)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1)
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {A : RealAxis.HeatSymbol} {D : Kinetic} {s : ℝ} (p : Medium A D s δ)
    (ha : A = matrixHeat G hG) (he : D = matrixKinetic G hG) (hs : s = w^2)
    (hp : Decay.Prepared p.U w heatCost) (χ : C(UnitTorus,ℝ)) {r : ℝ} (hr : 0 < r)
    (hl : ∀ x y, |χ x - χ y| ≤ r*dist x y) :
    ‖Screen.multiplication χ*p.step.R - p.step.R*Screen.multiplication χ‖ ≤
      HalfMask.price δ κ * r * w^3 := by
  subst A D s
  exact HalfMask.inverse_comm hw hu hd hk.1 (hk.2 hw hu hπ hG p hp) χ hr hl

namespace Track
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} (x : Track b ω)

theorem medium_time (d : ℕ) : (x.level d).s = b.p.r.t (b.j-d+1) := by
  cases d with
  | zero => rfl
  | succ d => exact x.time d

theorem inverse_comm (hr : b.p.Origin W φ L B) {κ : ℝ} (hk : Slope (10*q.setup.δ) κ)
    (hu : b.radius ≤ 1) (hπ : 2*Real.pi*b.radius ≤ 1) (d : ℕ) (c : Lens) :
    let w := Real.sqrt (x.level d).s
    ‖b.localizer c * (x.medium d).step.R - (x.medium d).step.R * b.localizer c‖ ≤
      HalfMask.price (10*q.setup.δ) κ * (c.slope/b.radius) * w^3 := by
  intro w
  have hw : 0 < w := Real.sqrt_pos.mpr (x.level d).stage.pos
  have he : (x.level d).s = w^2 := (Real.sq_sqrt (x.level d).stage.pos.le).symm
  have hw' : w ≤ b.radius := Real.sqrt_le_sqrt (x.prior d)
  have hj : b.j-d < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  obtain ⟨G,hG,hD,hA⟩ := hr.represent (b.j-d)
  have h : Decay.Prepared (x.medium d).U w heatCost := hr.prepared hj ω hw
    (((b.p.r.step _ hj).1.trans_eq (x.medium_time d).symm).trans_eq he)
  exact comm_bound hk (mul_pos (by norm_num) q.setup.pos) hw (hw'.trans hu)
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans hπ) (x.medium d)
    hA hD he h _ (div_pos c.slope_pos b.radius_pos) (c.torus_lip b.site.z b.radius_pos)

end Track
end Critical.Shield.Alarm
