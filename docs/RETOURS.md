# Retours de l'utilisateur, et réponses

Ce fichier sert à échanger avec l'orchestrateur pendant que l'utilisateur est loin de fataepyc. L'utilisateur écrit ici
depuis GitHub (une entrée datée par message, en haut de la liste). L'orchestrateur relit ce fichier à chaque réveil
(`git fetch github`), applique ce qui est demandé et répond sous l'entrée, en français et sans jargon. L'état du travail
est dans `WORKLOG.md`, section `### POUR TON RETOUR`, et le plan dans `docs/PLAN-AUTONOME.md`.

## Questions en attente de l'utilisateur

- Envoyer aux auteurs du vérificateur VeriPB le correctif qui accélère d'environ 10 fois la vérification de la famille
  is (`bench/tuning/isfam/veripb-hybrid.patch`, record D-0390) ?
- Activer par défaut les contraintes par valeur pour les all_different créés par inverse (BAGUETTE_INVERSE_AMO, record
  D-0396) ? Ce réglage est plus rapide sur tous les axes mesurés, mais n'a gagné aucune réponse vérifiée, ce que la
  règle écrite avant les runs demandait.

## Entrées

(aucune pour l'instant)
