import Critical.ContactEighthSupply
import Critical.JointScanSeries

/-! The single-threshold family used at first contact also pays
for the differences of ordinary probes on the activation scan. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

theorem track_field (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    courseField v.p j x = r.field j x := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hk : IsDomainInverse v.p.a.D (v.p.pre j).ref.G := by rw [← hd]; exact (v.p.pre j).ref.inv
  funext z
  obtain ⟨e⟩ := r.exists_field h.regular hj hx z
  rw [r.field_eq j x z e]
  exact (Mass.frozen (U := (v.p.pre j).V z) (Mass.inverse v.p.a hk (t := radiusTime x))
    e.eqn (fun u => by
      change (v.p.pre j).ref.D u + (v.p.pre j).V z (u:UnitTorusL2) +
        Screen.corr v.p.a (radiusTime x) (u:UnitTorusL2) =
        v.p.a.D u + Screen.corr v.p.a (radiusTime x) (u:UnitTorusL2) +
          (v.p.pre j).V z (u:UnitTorusL2)
      rw [hd,add_right_comm])).2

theorem point_estimates {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {f z₁ c : ℝ} (h : ∀ n, (b n).p.Origin W φ L B)
    (hp : ∀ K > 0, ∀ᶠ n in atTop, ∀ j ≤ (b n).j, ∀ x ∈ (b n).p.r.arc j,
      NearPoints (b n).p P j x f z₁ K c) :
    PointEstimates b f z₁ c := by
  intro K hK
  filter_upwards [hp K hK] with n hn
  intro j hj x hx
  have h₀ : j < (b n).p.r.k := hj.trans_lt (b n).inside
  have he : x ∈ (b n).p.r.arc j := by
    rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left h₀.le,min_eq_left h₀]
    exact hx
  have hi := hn j hj x he
  rw [NearPoints,track_field _ (h n) hj hx] at hi
  exact hi

end Critical.Shield.Alarm.OffBall.Source.Scan
