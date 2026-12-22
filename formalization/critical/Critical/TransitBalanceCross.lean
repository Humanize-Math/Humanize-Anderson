import Critical.TransitBalanceDose

/-! The terminal comparison only requires spatial transfer before the
insertion. Hence the construction works also when j+1 is the last index. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace
local instance transitBalanceCrossInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n κ : ℝ} {s : Setup β}
    (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (hn : 0 < n) (j : ℕ)
    {G : KineticMatrix} (hG : matrixCube G (1/8))

structure LastPair (κ : ℝ) where
  valid : j < r.k
  gap : 0 < κ
  pre : Tape j → CrossMedium s hG (crossRadius r j)
  post : Tape j → CrossMedium s hG (crossRadius r j)
  before : ∀ u, (pre u).U =
    (m.startAt i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j).V u
  after : ∀ u, (post u).U =
    (m.startAt i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j (j+1)).V u
  first : ∀ u, (pre u).Transfer (crossRadius r j) κ
  increment : ∀ u, ‖(post u).U-(pre u).U‖ ≤ 4*s.M/(crossRadius r j)^2

theorem charge_terminal (fit : Fits s N n m.width.B) (good : s.Good N n)
    (hp : Seed.Principal (matrixKinetic G hG))
    (hc : ∀ u, τ*‖(base i B c (matrixKinetic G hG) j).V u‖ ≤ 1/8)
    (hj : j < r.k) (hs : Slope (10*s.δ) κ)
    (hπ : 2*Real.pi*crossRadius r j ≤ 1) :
    Nonempty (LastPair i m r B c hn j hG κ) := by
  let w := crossRadius r j
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let y := m.startAt i r B c d a hn j (j+1)
  let h (u : Tape j) := f.run b u hp (hc u) good (m.replay_geometry i r B c d hn j hG fit rfl u)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hw' : w^2 = r.t (j+1) := Real.sq_sqrt (r.pos _).le
  have hu : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ hj⟩
  obtain ⟨q,hq,_,hq''⟩ := snapshots i m r B c hn j hG fit good hp hc hj hw
    ((r.step j hj).1.trans hw'.ge) hw'.le
  have he (u) : y.A u = d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [Sample.A,show y.ref = d from m.base_ref i r B c d a hn j (j+1)]
  have he' (u : Tape j) :
      Nonempty (Stage a (d.D + (y.V u).toLinearMap.comp UnitTorusDomain.subtype)
        (w^2) (10*s.δ)) := by
    rw [← he u]
    have ht : (h u).t (j+1) = r.t (j+1) := f.time b _
    apply stage y u (sq_pos_of_pos hw) (mul_pos (by norm_num) s.pos)
    exact (h u).evolution.at_radius hj (ht.le.trans hw'.ge)
      (by rw [ht,hw']; exact le_mul_of_one_le_left (r.pos _).le (by linarith only [s.pos]))
  let p (u) : CrossMedium s hG w := ⟨y.V u,y.symm u,Classical.choice (he' u)⟩
  refine ⟨⟨hj,hs.1,q,p,hq,fun _ => rfl,(fun u => hs.2 hw hu hπ hG _ (hq'' u)),
    ?_⟩⟩
  intro u
  rw [hq]
  let l := m.staged i r B c d a hn j j
  change ‖l.start.V u + l.U (fun _ => true) u - l.start.V u‖ ≤ 4*s.M/w^2
  rw [add_sub_cancel_left,hw']
  exact (h u).increment j hj

namespace LastPair
variable {i m r B c hn j hG} (h : LastPair i m r B c hn j hG κ)

theorem jump (u) : (h.post u).U-(h.pre u).U =
    (m.staged i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j).U (fun _ => true) u := by
  rw [h.after,h.before]
  let l := m.staged i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j j
  exact add_sub_cancel_left (l.start.V u) (l.U (fun _ => true) u)


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
local notation "ρ" => crossRadius r j
local notation "σ" => 10*s.δ

def normSq (p : Tape j → CrossMedium s hG ρ) (z : Space Ω) :=
  ‖(p (m.data W φ i r j z)).state unitVector‖^2

include h in
theorem price {E : ℝ} (he : 0 < E)
    (ha : ∀ l, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j l) ≤ E^2) :
    |∫ z, (normSq (m := m) (i := i) W φ h.post z - normSq (m := m) (i := i) W φ h.pre z) ∂supply P| ≤
      (1+4*doseBill σ κ (4*s.M)/σ^2)*E := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let A := m.active W φ i r B c d a hn j
  let Z := m.data W φ i r j
  have hm (k) : MeasurableSet (A k) := CellsData.event_measurable _ _
  have hd : 0 < σ := mul_pos (by norm_num) s.pos
  have hw : 0 < ρ := Real.sqrt_pos.mpr (r.pos _)
  have hu : ρ ≤ 1 := Real.sqrt_le_one.mpr (r.unit _ h.valid)
  have hl (z) (k) (u) (hf : Inside u ((r.tiles j).center k) ρ) :
      Inside (((h.post (Z z)).U-(h.pre (Z z)).U) u) ((r.tiles j).center k) (2*ρ) ∧
      ((∀ l ∈ neighborhood (r.tiles j) k 4, z ∉ A l) →
        ((h.post (Z z)).U-(h.pre (Z z)).U) u = 0) := by
    rw [h.jump]
    have hl := insertion_cell i m r B c d a hn j k (Z z) u hf
    refine ⟨hl.1,fun ht => hl.2 ?_⟩
    intro l hl'
    have h₀ : z ∉ m.active W φ i r B c d a hn j l := ht l hl'
    rw [m.active_eq] at h₀
    exact h₀
  obtain ⟨Y,hy,hc,hh⟩ := dose_l2 hw hu hd h.gap (r.tiles j)
    (fun z => h.post (Z z)) (fun z => h.pre (Z z)) (fun z => h.first (Z z))
    (mul_nonneg (by norm_num) s.nonneg) (sq_nonneg E) A hm ha (fun z => h.increment (Z z)) hl
  exact dose_squares (fun z => h.post (Z z)) (fun z => h.pre (Z z)) hw hu hd he hy hc hh

end LastPair
end Critical.Shield.Alarm.Mass

